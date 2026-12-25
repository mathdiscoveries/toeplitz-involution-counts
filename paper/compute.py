"""Hermetic exact computation for toeplitz-involution-counts.

Every computed number in the manuscript is derived here from first principles
with exact integer arithmetic (no floats, no reads of any manuscript file) and
emitted through `Emitter`:
exhaustive Toeplitz matrix squaring, Berlekamp and distinct-degree factor
counts, the prime-size and small-size formulas, the product-criterion and
shift-algebra checks, the Kucerovsky--Mousavand--Sarraf `n = 3` enumeration,
and the Section 1 binary replay box. It also emits every plotted value of
Figure 3 (auxiliary keys `plot_phi_<q>_<n>`), so the figure scripts read
`numbers.json` and import `brute_cases()`, `field()` and the Figure 2 helpers
from this module instead of computing anything themselves.
"""

# Standard Library
import itertools

# First Party
from ouropen_emit import Emitter

# Table 2 grid and Figure 3 range (input parameters, not results).
TABLE_QS = (2, 3, 4, 5, 7, 9)
TABLE_N_MAX = 10
PLOT_QS = (2, 4, 8, 3, 5, 7, 9)
PLOT_N_MAX = 12
# Section 6.1 spike examples (n, q): n | q - 1, then n | q^2 - 1.
SPIKE_CASES = ((6, 7), (8, 3))
# Odd prime powers checked against Theorems 8--10 and Corollaries 11--15.
PRIME_Q_MAX = 49
PRIME_ELL_MAX = 13
# Field sizes skipped by the factor-count cross-check (beyond the brute sizes).
FACTOR_SKIP = (17, 19, 23)
FACTOR_N_MAX = 8
# Primes for the KMS n = 3 enumeration.
KMS_PRIMES = (5, 7, 11, 13)
# The two odd fields used to illustrate the n = 5 breakdown.
N5_EXAMPLE_QS = (3, 11)
# Binary extension fields for the 2 x 2 MDS-involution check (Section 4).
MDS_QS = (4, 8)


# ---------------------------------------------------------------- arithmetic


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_power_parts(q):
    """Return `(p, k)` when `q = p^k` with `p` prime and `k >= 1`, else None."""
    if q < 2:
        return None
    p = next(d for d in range(2, q + 1) if q % d == 0)
    k, rest = 0, q
    while rest % p == 0:
        rest //= p
        k += 1
    return (p, k) if rest == 1 else None


def exact_quotient(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(f'{b} does not divide {a}')
    return q


class Field:
    """Exact finite field GF(p^k) on integer codes 0..q-1."""

    def __init__(self, p, k=1):
        self.p, self.k, self.q = p, k, p**k
        self.char_two = p == 2
        if k == 1:
            self._build([0, 1])
            return
        for tail in itertools.product(range(p), repeat=k):
            if tail[0] and self._build(list(tail) + [1]):
                return
        raise ValueError(f'no irreducible modulus for GF({p}^{k})')

    def _digits(self, x):
        out = []
        for _ in range(self.k):
            x, d = divmod(x, self.p)
            out.append(d)
        return out

    def _code(self, ds):
        out = 0
        for d in reversed(ds):
            out = out * self.p + d
        return out

    def _polymul(self, da, db, mod):
        p, k = self.p, self.k
        prod = [0] * (2 * k - 1)
        for i, a in enumerate(da):
            for j, b in enumerate(db):
                prod[i + j] += a * b
        for top in range(2 * k - 2, k - 1, -1):
            coef = prod[top] % p
            if coef:
                for j in range(k + 1):
                    prod[top - k + j] -= coef * mod[j]
        return self._code([x % p for x in prod[:k]])

    def _build(self, mod):
        q = self.q
        digits = [self._digits(x) for x in range(q)]
        mul = [[self._polymul(da, db, mod) for db in digits] for da in digits]
        inv = [None] * q
        for a in range(1, q):
            inv[a] = next((b for b in range(1, q) if mul[a][b] == 1), None)
            if inv[a] is None:
                return False
        self.mul, self.inv = mul, inv
        self.add = [
            [self._code([(a + b) % self.p for a, b in zip(da, db)]) for db in digits]
            for da in digits
        ]
        self.neg = [self._code([(-a) % self.p for a in da]) for da in digits]
        self.sub = [[self.add[a][self.neg[b]] for b in range(q)] for a in range(q)]
        return True

    def power(self, a, e):
        out = 1
        for _ in range(e):
            out = self.mul[out][a]
        return out

    def from_int(self, m):
        return self._code([m % self.p] + [0] * (self.k - 1))


class Zmod:
    """The commutative ring Z/mZ (for the product-criterion check)."""

    def __init__(self, m):
        self.q = m
        self.add = [[(a + b) % m for b in range(m)] for a in range(m)]
        self.mul = [[(a * b) % m for b in range(m)] for a in range(m)]


FIELD_CACHE = {}


def field(q):
    if q not in FIELD_CACHE:
        parts = prime_power_parts(q)
        if parts is None:
            raise ValueError(f'{q} is not a prime power')
        FIELD_CACHE[q] = Field(*parts)
    return FIELD_CACHE[q]


# --------------------------------------------------------------- polynomials


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def psub(F, a, b):
    m = max(len(a), len(b))
    a = a + [0] * (m - len(a))
    b = b + [0] * (m - len(b))
    return ptrim([F.sub[x][y] for x, y in zip(a, b)])


def pmul(F, a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            row = F.mul[x]
            for j, y in enumerate(b):
                if y:
                    out[i + j] = F.add[out[i + j]][row[y]]
    return ptrim(out)


def pmod(F, a, b):
    rem = list(a)
    lead_inv = F.inv[b[-1]]
    db = len(b) - 1
    for top in range(len(rem) - 1, db - 1, -1):
        coef = rem[top]
        if coef:
            factor = F.mul[coef][lead_inv]
            for j, y in enumerate(b):
                rem[top - db + j] = F.sub[rem[top - db + j]][F.mul[factor][y]]
    return ptrim(rem[:db])


def pmonic(F, a):
    lead_inv = F.inv[a[-1]]
    return [F.mul[lead_inv][x] for x in a]


def pgcd(F, a, b):
    while b:
        a, b = b, pmod(F, a, b)
    return pmonic(F, a) if a else []


def ppow(F, a, e):
    out = [1]
    for _ in range(e):
        out = pmul(F, out, a)
    return out


def ppowmod(F, a, e, m):
    out, base = [1], pmod(F, a, m)
    while e:
        e, bit = divmod(e, 2)
        if bit:
            out = pmod(F, pmul(F, out, base), m)
        base = pmod(F, pmul(F, base, base), m)
    return pmod(F, out, m)


def pderiv(F, a):
    return ptrim([F.mul[F.from_int(i)][c] for i, c in enumerate(a)][1:])


def binomial_poly(F, n, theta):
    """Coefficient list of `x^n - theta` (lowest degree first)."""
    return [F.neg[theta]] + [0] * (n - 1) + [1]


def rank(F, rows):
    rows = [list(r) for r in rows]
    out, ncols = 0, len(rows[0]) if rows else 0
    for col in range(ncols):
        pivot = next((i for i in range(out, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[out], rows[pivot] = rows[pivot], rows[out]
        lead_inv = F.inv[rows[out][col]]
        rows[out] = [F.mul[lead_inv][x] for x in rows[out]]
        for i in range(len(rows)):
            if i != out and rows[i][col]:
                f = rows[i][col]
                rows[i] = [F.sub[x][F.mul[f][y]] for x, y in zip(rows[i], rows[out])]
        out += 1
    return out


def factor_count_berlekamp(F, f):
    """Number of distinct monic irreducible factors of a squarefree-agnostic `f`."""
    n = len(f) - 1
    xq = ppowmod(F, [0, 1], F.q, f)
    row, rows = [1], []
    for i in range(n):
        dense = row + [0] * (n - len(row))
        dense[i] = F.sub[dense[i]][1]
        rows.append(dense)
        row = pmod(F, pmul(F, row, xq), f)
    return n - rank(F, rows)


def factor_count_ddf(F, f):
    n = len(f) - 1
    x_mod = pmod(F, [0, 1], f)
    h, found = x_mod, {}
    for d in range(1, n + 1):
        h = ppowmod(F, h, F.q, f)
        g = pgcd(F, f, psub(F, h, x_mod))
        known = sum(e * found[e] for e in found if d % e == 0)
        found[d] = exact_quotient(len(g) - 1 - known, d)
    return sum(found.values())


R_CACHE = {}


def r_n(F, n, theta):
    key = (F.q, n, theta)
    if key not in R_CACHE:
        R_CACHE[key] = factor_count_berlekamp(F, binomial_poly(F, n, theta))
    return R_CACHE[key]


def phi_formula(F, n):
    """`phi(n, q)` from Theorem 1 (odd q) or Theorems 3--4 (even q)."""
    q = F.q
    if not F.char_two:
        return 2 + sum(2 ** r_n(F, n, t) - 2 for t in range(1, q))
    t, rem = divmod(n, 2)
    return 2 * q**t - 1 if rem else (q + 1) * q**t - q


def iota_formula(F, n):
    """`iota(n, q)` from Proposition 16 (every q)."""
    return 2 + sum(2 ** r_n(F, n, t) - 2 for t in range(1, F.q))


def ord_mod(q, ell):
    o, x = 1, q % ell
    while x != 1:
        x = (x * q) % ell
        o += 1
    return o


def phi_prime_size(q, p, ell):
    """`phi(ell, q)` from Theorems 8--10 (odd q, prime ell)."""
    if ell == p:
        return 2
    if (q - 1) % ell == 0:
        return 2 + exact_quotient(q - 1, ell) * (2**ell - 2)
    o = ord_mod(q, ell)
    return 2 + (q - 1) * (2 ** (1 + exact_quotient(ell - 1, o)) - 2)


def phi_small_size(q, p, n):
    """`phi(n, q)` for n in {2, 3, 4, 5} from Corollaries 11--14 (odd q)."""
    if n == 2:
        return q + 1
    if n == 3:
        return 2 if p == 3 else 2 * q
    if n == 4:
        return 4 * q - 2
    if p == 5:
        return 2
    return 6 * (q - 1) + 2 if q % 5 in (1, 4) else 2 * (q - 1) + 2


# ------------------------------------------------------------ Toeplitz tools


def toeplitz_rows(n, c):
    """Rows of `(c_{i-j})` from the diagonal tuple `c[d + n - 1] = c_d`."""
    return [[c[i - j + n - 1] for j in range(n)] for i in range(n)]


def matmul(R, A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = 0
            for h in range(n):
                acc = R.add[acc][R.mul[A[i][h]][B[h][j]]]
            row.append(acc)
        out.append(row)
    return out


def is_toeplitz(M):
    n = len(M)
    return all(M[i + 1][j + 1] == M[i][j] for i in range(n - 1) for j in range(n - 1))


def memberships(F, n, c):
    """Subspaces U, L, C_theta (theta != 0) containing the Toeplitz matrix `c`."""
    u = [c[d + n - 1] for d in range(1, n)]
    v = [c[d - 1] for d in range(1, n)]
    out = []
    if not any(u):
        out.append('U')
    if not any(v):
        out.append('L')
    for t in range(1, F.q):
        row = F.mul[t]
        if all(vi == row[ui] for ui, vi in zip(u, v)):
            out.append(('C', t))
    return out


def enumerate_toeplitz(F, n, full=False):
    """Square every n x n Toeplitz matrix over F; count phi, iota and families."""
    q, m = F.q, 2 * n - 1
    add, mul = F.add, F.mul
    cells = []
    for i in range(n):
        for j in range(n):
            pairs = [(i - h + n - 1, h - j + n - 1) for h in range(n)]
            cells.append((i, j, pairs, 1 if i == j else 0, i - j + n - 1))
    out = {'phi': 0, 'iota': 0, 'tsq': 0, 'fam': {}, 'line_failures': 0}
    fam = out['fam']
    for c in itertools.product(range(q), repeat=m):
        inv_ok = idem_ok = True
        sq = {} if full else None
        for i, j, pairs, ident, diag in cells:
            acc = 0
            for a, b in pairs:
                acc = add[acc][mul[c[a]][c[b]]]
            if full:
                sq[i, j] = acc
            if inv_ok and acc != ident:
                inv_ok = False
            if idem_ok and acc != c[diag]:
                idem_ok = False
            if not (full or inv_ok or idem_ok):
                break
        scalar = not any(c[d] for d in range(m) if d != n - 1)
        if full:
            square_t = all(
                sq[i + 1, j + 1] == sq[i, j] for i in range(n - 1) for j in range(n - 1)
            )
            owners = memberships(F, n, c)
            out['tsq'] += square_t
            if square_t != bool(owners) or (not scalar and len(owners) > 1):
                out['line_failures'] += 1
        out['iota'] += idem_ok
        if inv_ok:
            out['phi'] += 1
            if scalar:
                fam['scalar'] = fam.get('scalar', 0) + 1
            else:
                owners = memberships(F, n, c)
                if len(owners) != 1:
                    out['line_failures'] += 1
                for o in owners:
                    key = 'C' if isinstance(o, tuple) else o
                    fam[key] = fam.get(key, 0) + 1
    return out


def product_criterion_holds(R, n, alpha, beta):
    """Lemma 19's condition alpha_i beta_{-j} = alpha_{i-n} beta_{n-j}."""
    return all(
        R.mul[alpha[i + n - 1]][beta[-j + n - 1]] == R.mul[alpha[i - 1]][beta[2 * n - 1 - j]]
        for i in range(1, n)
        for j in range(1, n)
    )


def mulmod_binomial(F, g, h, n, theta):
    out = [0] * n
    for i, x in enumerate(g):
        if x:
            row = F.mul[x]
            for j, y in enumerate(h):
                if y:
                    e, term = i + j, row[y]
                    if e >= n:
                        e -= n
                        term = F.mul[theta][term]
                    out[e] = F.add[out[e]][term]
    return out


def z_matrix(F, n, theta):
    Z = [[0] * n for _ in range(n)]
    for j in range(n - 1):
        Z[j + 1][j] = 1
    Z[0][n - 1] = F.add[Z[0][n - 1]][theta]
    return Z


def phi_map(F, n, powers, g):
    out = [[0] * n for _ in range(n)]
    for d, gd in enumerate(g):
        if gd:
            P = powers[d]
            for i in range(n):
                for j in range(n):
                    if P[i][j]:
                        out[i][j] = F.add[out[i][j]][F.mul[gd][P[i][j]]]
    return out


# -------------------------------------------------------------- sweep setup


def brute_cases():
    """Exhaustive `(q, n, full)` cases; `full` adds Lemma 20 and Proposition 21 checks."""
    # n = 1 cases use full=False because Lemma 20 and Proposition 21 need n >= 2.
    return [
        (2, 1, False), (2, 2, True), (2, 3, True), (2, 4, True), (2, 5, True), (2, 6, True),
        (2, 7, False), (2, 8, False),
        (3, 1, False), (3, 2, True), (3, 3, True), (3, 4, True), (3, 5, False),
        (4, 1, False), (4, 2, True), (4, 3, True), (4, 4, False),
        (5, 1, False), (5, 2, True), (5, 3, True), (5, 4, False),
        (7, 1, False), (7, 2, True), (7, 3, False),
        (8, 1, False), (8, 2, True), (8, 3, False),
        (9, 1, False), (9, 2, True), (9, 3, False),
        (11, 2, True), (13, 2, True),
        (16, 2, False), (25, 2, False), (27, 2, False),
    ]


def odd_prime_powers_upto(bound):
    return [q for q in range(3, bound + 1, 2) if prime_power_parts(q) is not None]


def factor_fields():
    max_q = max(q for q, _, _ in brute_cases())
    return [
        q for q in range(2, max_q + 1)
        if prime_power_parts(q) is not None and q not in FACTOR_SKIP
    ]


def insep_cases():
    """Odd-q pairs `(q, n)` with `p | n` (Proposition 2)."""
    return [(3, 3), (3, 6), (3, 9), (9, 3), (9, 6), (5, 5), (5, 10), (7, 7), (25, 5), (27, 6)]


def product_cases():
    return [(field(2), 3, None), (Zmod(4), 2, None), (Zmod(6), 2, 36), (field(3), 3, 40)]


def algebra_cases():
    return [(2, 3), (2, 4), (3, 3), (4, 2), (5, 2)]


def product_right_count(m, cap):
    return m if cap is None else len(range(0, m, max(1, m // cap)))


def prod_disagreements_for(R, n, cap):
    mats = list(itertools.product(range(R.q), repeat=2 * n - 1))
    right = mats if cap is None else mats[:: max(1, len(mats) // cap)]
    rows_right = [(beta, toeplitz_rows(n, beta)) for beta in right]
    bad = 0
    for alpha in mats:
        A = toeplitz_rows(n, alpha)
        for beta, B in rows_right:
            bad += is_toeplitz(matmul(R, A, B)) != product_criterion_holds(R, n, alpha, beta)
    return bad, len(mats) * len(right)


def alg_failures_for(q, n, theta):
    """Lemma 22 (Z_theta^n = theta, multiplicativity) and Lemma 23 (transpose)."""
    F = field(q)
    ident = [[int(i == j) for j in range(n)] for i in range(n)]
    Z = z_matrix(F, n, theta)
    powers = [ident]
    for _ in range(n):
        powers.append(matmul(F, powers[-1], Z))
    bad = int(powers[n] != [[theta if i == j else 0 for j in range(n)] for i in range(n)])
    elems = [list(g) for g in itertools.product(range(q), repeat=n)]
    pairs = [(g, phi_map(F, n, powers[:n], g)) for g in elems]
    for g, M in pairs:
        for h, N in pairs:
            prod = matmul(F, M, N)
            bad += prod != phi_map(F, n, powers[:n], mulmod_binomial(F, g, h, n, theta))
            if not theta:
                lhs = [list(r) for r in zip(*prod)]
                rhs = matmul(F, [list(r) for r in zip(*M)], [list(r) for r in zip(*N)])
                bad += lhs != rhs
    return bad, len(pairs) * len(pairs)


def kms_counts(p):
    """Nonzero triples solving t0^2 + 2 t1 t-1 = 1 and the involutions among them."""
    F = field(p)
    two = F.from_int(2)
    ident = [[int(i == j) for j in range(3)] for i in range(3)]
    triples = valid = 0
    for t0, t1, tm1 in itertools.product(range(1, p), repeat=3):
        if F.add[F.mul[t0][t0]][F.mul[two][F.mul[t1][tm1]]] != 1:
            continue
        triples += 1
        t2, tm2 = kms_corner(F, t0, t1, tm1)
        T = toeplitz_rows(3, (tm2, tm1, t0, t1, t2))
        valid += matmul(F, T, T) == ident
    return triples, valid


def kms_corner(F, t0, t1, tm1):
    """Solve the corner equations: t2 = -t1^2/(2 t0), t-2 = -t-1^2/(2 t0)."""
    denom = F.inv[F.mul[F.from_int(2)][t0]]
    return F.neg[F.mul[F.mul[t1][t1]][denom]], F.neg[F.mul[F.mul[tm1][tm1]][denom]]


def nonscalar_involutions_3(p):
    """Direct count of non-scalar 3 x 3 Toeplitz involutions over F_p."""
    res = enumerate_toeplitz(field(p), 3)
    return res['phi'] - res['fam'].get('scalar', 0)


def binary_box_replay():
    """The Section 1 Python box, line for line (verified verbatim during build).

    Raises AssertionError if any binary count disagrees with Corollaries 5
    and 7; returns True otherwise.
    """
    from itertools import product
    for n in (2, 3, 4):
        r, cnt = range(n), 0
        for c in product((0, 1), repeat=2 * n - 1):
            T = [[c[i - j + n - 1] for j in r] for i in r]
            sq = [[sum(T[i][k] * T[k][j] for k in r) % 2
                   for j in r] for i in r]
            cnt += sq == [[int(i == j) for j in r] for i in r]
        t, rem = divmod(n, 2)
        assert cnt == (2 * 2**t - 1 if rem else 3 * 2**t - 2)
    return True


def orbit_count(n, t):
    """Orbits of j -> j + t on Z/nZ."""
    return len({min((j + k * t) % n for k in range(n)) for j in range(n)})


def tex_table_rows(rows):
    return '\n'.join(' & '.join(str(x) for x in row) + r' \\' for row in rows)


# ---------------------------------------------------------------------- main


def emit_tables(e):
    cols = list(range(1, TABLE_N_MAX + 1))
    table = [[q] + [phi_formula(field(q), n) for n in cols] for q in TABLE_QS]
    e.emit_table('phi_table_header', r'$q \backslash n$ & ' + ' & '.join(map(str, cols)) + r' \\')
    e.emit_table('phi_table', tex_table_rows(table))
    e.emit('table_n_max', TABLE_N_MAX, note='input_param: largest n in Table 2')
    e.emit('plot_n_max', PLOT_N_MAX, note='input_param: largest n in Figure 3')
    return table


def check_brute(e, table):
    bc = brute_cases()
    brute_set = {(q, n) for q, n, _ in bc}
    max_size = max(q ** (2 * n - 1) for q, n, _ in bc)
    for row in table:
        for n in range(1, TABLE_N_MAX + 1):
            if row[0] ** (2 * n - 1) <= max_size:
                e.check(f'table_case_brute_{row[0]}_{n}', (row[0], n) in brute_set)
    tsq_bad = fam_bad = phi_bad = 0
    brute_phi = {}
    for q, n, full in bc:
        F = field(q)
        res = enumerate_toeplitz(F, n, full=full)
        brute_phi[q, n] = res['phi']
        phi_bad += res['phi'] != phi_formula(F, n) or res['iota'] != iota_formula(F, n)
        phi_bad += res['line_failures']
        if full:
            tsq_bad += res['tsq'] != q + (q + 1) * (q**n - q)
        exp_tri = q ** (n // 2) - 1 if F.char_two else 0
        fam_bad += res['fam'].get('U', 0) != exp_tri or res['fam'].get('L', 0) != exp_tri
    e.check('brute_phi_iota_lines', phi_bad == 0, f'{phi_bad} mismatches')
    e.check('brute_square_count', tsq_bad == 0, f'{tsq_bad} mismatches')
    e.check('brute_triangular_families', fam_bad == 0, f'{fam_bad} mismatches')
    odd_tri = sum(
        enumerate_toeplitz(field(q), 2)['fam'].get(k, 0) for q in (3, 5) for k in ('U', 'L')
    )
    full_cases = [c for c in bc if c[2]]
    e.emit('brute_pairs', len(bc), note='(q, n) pairs enumerated exhaustively')
    e.emit('brute_qmax', max(q for q, _, _ in bc), note='largest q enumerated')
    e.emit('brute_mats', sum(q ** (2 * n - 1) for q, n, _ in bc), note='matrices squared')
    e.emit('brute_max_size', max_size, note='largest q^(2n-1) enumerated')
    e.emit('odd_tri_involutions', odd_tri, note='non-scalar triangular involutions, odd q')
    e.emit('full_pairs', len(full_cases), note='pairs with full Lemma 20 enumeration')
    e.emit('full_mats', sum(q ** (2 * n - 1) for q, n, _ in full_cases), note='full matrices')
    return brute_phi


def emit_plot_series(e, brute_phi):
    """Figure 3: every plotted `phi(n, q)`, cross-checked where possible.

    Each value comes from `phi_formula` (Theorems 1, 3 and 4). It must equal
    the exhaustive enumeration whenever `(q, n)` is a brute case, and for odd
    `q` it must equal Corollaries 11--14 (`n <= 5`) and Theorems 8--10
    (prime `n`), which are computed by separate code paths.
    """
    points = brute_points = formula_points = 0
    for q in PLOT_QS:
        F = field(q)
        for n in range(1, PLOT_N_MAX + 1):
            value = phi_formula(F, n)
            if (q, n) in brute_phi:
                e.check(f'plot_brute_{q}_{n}', brute_phi[q, n] == value,
                        f'{brute_phi[q, n]} != {value}')
                brute_points += 1
            if not F.char_two and 2 <= n <= 5:
                e.check(f'plot_small_{q}_{n}', value == phi_small_size(q, F.p, n))
                formula_points += 1
            elif not F.char_two and is_prime(n):
                e.check(f'plot_prime_{q}_{n}', value == phi_prime_size(q, F.p, n))
                formula_points += 1
            e.emit(f'plot_phi_{q}_{n}', value, note=f'phi({n}, {q}), Figure 3', auxiliary=True)
            points += 1
    e.check('plot_points_grid', points == len(PLOT_QS) * PLOT_N_MAX, str(points))
    e.emit('plot_points', points, note='plotted values in Figure 3')
    e.emit('plot_brute_points', brute_points, note='plotted values also enumerated')
    e.emit('plot_formula_points', formula_points, note='odd-q plotted values vs Cors 11-14, Thms 8-10',
           auxiliary=True)
    for tag, (n, q) in zip('ab', SPIKE_CASES):
        F = field(q)
        value = phi_formula(F, n)
        modulus = q - 1 if tag == 'a' else q * q - 1
        e.check(f'spike_{tag}_divides', modulus % n == 0, f'{n} does not divide {modulus}')
        e.check(f'spike_{tag}_local_max',
                phi_formula(F, n - 1) < value > phi_formula(F, n + 1))
        e.emit(f'spike_{tag}_n', n, note='input_param: Section 6.1 spike size')
        e.emit(f'spike_{tag}_q', q, note='input_param: Section 6.1 spike field')
        e.emit(f'spike_{tag}_phi', value, note=f'phi({n}, {q})')


def check_factors(e):
    ff = factor_fields()
    ns = range(1, FACTOR_N_MAX + 1)
    bad = sum(
        factor_count_berlekamp(field(q), f) != factor_count_ddf(field(q), f)
        for q in ff
        for n in ns
        for theta in range(1, q)
        for f in (binomial_poly(field(q), n, theta),)
    )
    e.check('factor_disagreements_zero', bad == 0, f'{bad} Berlekamp vs DDF disagreements')
    e.emit('binomials', sum(q - 1 for q in ff for _ in ns), note='binomials x^n - theta')
    e.emit('factor_nmax', FACTOR_N_MAX, note='input_param: largest n in the factor check')
    e.emit('factor_fields', len(ff), note='fields in the factor check')
    e.emit('factor_disagreements', bad, note='Berlekamp vs DDF disagreements')
    insep = 0
    for q, n in insep_cases():
        F = field(q)
        a, m = 0, n
        while m % F.p == 0:
            m //= F.p
            a += 1
        ex = F.p**a
        for theta in range(1, q):
            betas = [b for b in range(1, q) if F.power(b, ex) == theta]
            g = binomial_poly(F, m, betas[0])
            ok = (
                len(betas) == 1
                and ppow(F, g, ex) == binomial_poly(F, n, theta)
                and pgcd(F, g, pderiv(F, g)) == [1]
                and r_n(F, n, theta) == factor_count_berlekamp(F, g)
            )
            e.check(f'insep_{q}_{n}_{theta}', ok)
            insep += 1
    e.emit('insep_triples', insep, note='odd-q inseparable triples (q, n, theta)')


def check_prime_and_small(e):
    odd_qs = odd_prime_powers_upto(PRIME_Q_MAX)
    ells = [ell for ell in range(2, PRIME_ELL_MAX + 1) if is_prime(ell)]
    pairs = bad = 0
    for q in odd_qs:
        F = field(q)
        for ell in ells:
            if q > 31 and ell > 7:
                continue
            pairs += 1
            bad += phi_formula(F, ell) != phi_prime_size(q, F.p, ell)
    e.check('prime_size_vs_theorem1', bad == 0, f'{bad} mismatches')
    small_bad = 0
    for q in odd_qs:
        F = field(q)
        for n in (2, 3, 4, 5):
            small_bad += phi_formula(F, n) != phi_small_size(q, F.p, n)
        small_bad += phi_formula(F, 5) == 8 * (q - 1) + 2
    e.check('small_sizes_and_breakdown', small_bad == 0, f'{small_bad} mismatches')
    e.emit('prime_pairs', pairs, note='(ell, q) pairs checked')
    e.emit('prime_qmax', max(odd_qs), note='input_param: largest odd q checked')
    e.emit('small_qs', len(odd_qs), note='odd prime powers q <= prime_qmax')
    qa, qb = N5_EXAMPLE_QS
    e.emit('n5_qa', qa, note='input_param: first n = 5 example field')
    e.emit('n5_qb', qb, note='input_param: second n = 5 example field')
    e.emit('phi_5_qa', phi_formula(field(qa), 5), note='phi(5, qa)')
    e.emit('extrap_5_qa', 8 * (qa - 1) + 2, note='8(qa - 1) + 2')
    e.emit('phi_5_qb', phi_formula(field(qb), 5), note='phi(5, qb)')
    e.emit('extrap_5_qb', 8 * (qb - 1) + 2, note='8(qb - 1) + 2')
    e.emit('iota_2_2', iota_formula(field(2), 2), note='iota(2, 2)')
    e.emit('phi_2_2', phi_formula(field(2), 2), note='phi(2, 2)')
    e.check('iota_ne_phi_even', iota_formula(field(2), 2) != phi_formula(field(2), 2))
    # Remark 24: the odd-q prime formulas fail at (3, 2) and (3, 4).
    for q in (2, 4):
        brute = enumerate_toeplitz(field(q), 3)['phi']
        wrong = phi_prime_size(q, 0, 3) if (q - 1) % 3 else 2 + (q - 1) // 3 * 6
        e.check(f'remark_domain_{q}', brute == phi_formula(field(q), 3) != wrong)
    # Corollary 13, q = 1 mod 4: orbit counts of j -> j + t on Z/4Z.
    orbits = [orbit_count(4, t) for t in range(4)]
    e.check('n4_orbits', orbits == [4, 1, 2, 1], str(orbits))
    e.emit('n4_tuple_sum', sum(2**r - 2 for r in orbits), note='sum over a four-tuple')
    # Section 6.1 collapse examples: phi(p^a, q) = 2 for odd q.
    for n, q in ((3, 3), (9, 3), (5, 5), (7, 7), (3, 9), (9, 9)):
        e.check(f'collapse_{n}_{q}', phi_formula(field(q), n) == 2)


def involution_coeffs(F, n):
    """Diagonal tuples `c` of the `n x n` Toeplitz involutions over F (Figure 2)."""
    ident = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for c in itertools.product(range(F.q), repeat=2 * n - 1):
        T = toeplitz_rows(n, c)
        if matmul(F, T, T) == ident:
            out.append(c)
    return out


def check_worked_examples(e):
    F3, F2 = field(3), field(2)
    # Figure 2 draws exactly these matrices.
    e.check('fig2_f3_n2', len(involution_coeffs(F3, 2)) == enumerate_toeplitz(F3, 2)['phi'])
    e.check('fig2_f2_n4', len(involution_coeffs(F2, 4)) == enumerate_toeplitz(F2, 4)['phi'])
    e.emit('phi_2_3', enumerate_toeplitz(F3, 2)['phi'], note='phi(2, 3)')
    e.check('ex_r2', (r_n(F3, 2, 1), r_n(F3, 2, 2)) == (2, 1))
    e.emit('phi_4_2', enumerate_toeplitz(F2, 4)['phi'], note='phi(4, 2)')
    e.check('ex_phi42_formula', enumerate_toeplitz(F2, 4)['phi'] == 3 * 2**2 - 2)
    e.emit('phi_4_3', enumerate_toeplitz(F3, 4)['phi'], note='phi(4, 3)')
    e.check('ex_r4', (r_n(F3, 4, 1), r_n(F3, 4, 2)) == (3, 2))
    e.check('ex_phi43_formula', phi_formula(F3, 4) == 2 + (2**3 - 2) + (2**2 - 2))
    e.check('box_replay', binary_box_replay())


def check_product_and_algebra(e):
    prod_bad = prod_pairs = 0
    for R, n, cap in product_cases():
        bad, count = prod_disagreements_for(R, n, cap)
        prod_bad += bad
        prod_pairs += count
        e.check(f'prod_count_{R.q}_{n}', count == R.q ** (2 * n - 1) * product_right_count(
            R.q ** (2 * n - 1), cap))
    alg_bad = alg_pairs = 0
    for q, n in algebra_cases():
        for theta in range(q):
            bad, count = alg_failures_for(q, n, theta)
            alg_bad += bad
            alg_pairs += count
    # The two totals below are printed in Section 6.2; a nonzero value fails the replay.
    e.check('prod_disagreements_zero', prod_bad == 0, f'{prod_bad} Lemma 19 disagreements')
    e.check('alg_failures_zero', alg_bad == 0, f'{alg_bad} Lemma 22-23 failures')
    e.emit('prod_pairs', prod_pairs, note='ordered Toeplitz pairs for Lemma 19')
    e.emit('prod_disagreements', prod_bad, note='Lemma 19 disagreements')
    e.emit('alg_pairs', alg_pairs, note='ordered polynomial pairs for Lemmas 22-23')
    e.emit('alg_failures', alg_bad, note='Lemma 22-23 failures')


def check_kms(e):
    """Proposition 25: the KMS n = 3 step."""
    for idx, p in enumerate(KMS_PRIMES):
        triples, valid = kms_counts(p)
        e.check(f'kms_triples_formula_{p}', triples == (p - 3) * (p - 1))
        e.check(f'kms_valid_formula_{p}', valid == 2 * (p - 1))
        e.check(f'kms_nonscalar_direct_{p}', nonscalar_involutions_3(p) == valid)
        e.check(f'kms_total_{p}', enumerate_toeplitz(field(p), 3)['phi'] == 2 * p)
        e.emit(f'kms_p{idx}', p, note='input_param: KMS enumeration prime')
        e.emit(f'kms_triples{idx}', triples, note=f'nonzero triples at p = {p}')
        e.emit(f'kms_invol{idx}', valid, note=f'non-scalar involutions at p = {p}')
    # Every prime p >= 7 has strictly more triples than 2(p - 1).
    e.check('kms_excess', all((p - 3) * (p - 1) > 2 * (p - 1) for p in KMS_PRIMES if p >= 7))
    # The two explicit F_7 witnesses.
    F = field(KMS_PRIMES[1])
    witnesses = (((3, 1, 3), (1, 2, 6)), ((3, 3, 1), (2, 1, 2)))
    for (t0, t1, tm1), expected in witnesses:
        t2, tm2 = kms_corner(F, t0, t1, tm1)
        T = toeplitz_rows(3, (tm2, tm1, t0, t1, t2))
        sq = matmul(F, T, T)
        kms_eq = F.add[F.mul[t0][t0]][F.mul[F.from_int(2)][F.mul[t1][tm1]]]
        e.check(f'kms_f7_{t0}{t1}{tm1}', kms_eq == 1 and sq[0][2] == 0 and sq[2][0] == 0
                and (t2, tm2, sq[0][1]) == expected, str((t2, tm2, sq[0][1])))
    # 9 t0^2 = 1 has exactly the two roots +-1/3 for every p in KMS_PRIMES.
    for p in KMS_PRIMES:
        roots = [t for t in range(p) if (9 * t * t - 1) % p == 0]
        inv3 = pow(3, p - 2, p)
        e.check(f'kms_nine_{p}', sorted(roots) == sorted({inv3, p - inv3}))


def mds_involutions_2(q):
    """2 x 2 Toeplitz [[a, b], [c, a]] over F_q that are involutory and MDS.

    MDS means every square submatrix is nonsingular: all four entries nonzero
    and the determinant nonzero.
    """
    F = field(q)
    ident = [[1, 0], [0, 1]]
    count = 0
    for a, b, c in itertools.product(range(1, q), repeat=3):
        T = [[a, b], [c, a]]
        det = F.sub[F.mul[a][a]][F.mul[b][c]]
        count += det != 0 and matmul(F, T, T) == ident
    return count


def check_mds_n2(e):
    """Section 4: 2 x 2 Toeplitz matrices over F_{2^m} that are MDS and involutory."""
    for idx, q in enumerate(MDS_QS):
        count = mds_involutions_2(q)
        e.check(f'mds_n2_formula_{q}', count == (q - 2) * (q - 1))
        e.emit(f'mds_q{idx}', q, note='input_param: binary extension field size')
        e.emit(f'mds_n2_count{idx}', count, note=f'2 x 2 MDS Toeplitz involutions over F_{q}')
    # The explicit witness [[w, w], [1, w]] over F_4 (w = code 2, w^2 = w + 1).
    F = field(MDS_QS[0])
    w = 2
    e.check('mds_witness', F.mul[w][w] == F.add[w][1]
            and matmul(F, [[w, w], [1, w]], [[w, w], [1, w]]) == [[1, 0], [0, 1]])


def main() -> None:
    e = Emitter()
    table = emit_tables(e)
    check_worked_examples(e)
    brute_phi = check_brute(e, table)
    emit_plot_series(e, brute_phi)
    check_factors(e)
    check_prime_and_small(e)
    check_product_and_algebra(e)
    check_kms(e)
    check_mds_n2(e)
    e.save()
    # Deterministic receipt line for the trust-boundary external artifact.
    print(f'COMPUTE CHECK: PASS ({len(e.checks)} checks, {len(e.values)} values)')


if __name__ == '__main__':
    main()
