# Exact Enumeration of Involutory Toeplitz Matrices over Finite Fields

Lean 4 + Mathlib formalization (`ToeplitzInvolutionCounts`) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/toeplitz-involution-counts
- **Repository:** https://github.com/mathdiscoveries/toeplitz-involution-counts
- **License:** Apache-2.0

## Formalized Results & Coverage

**Main results: 17 of 17 in Lean (100%) · abstract claims: 16 of 16 in Lean** — all 17 main results are compared in this package's Palomar comparison (`Challenge.lean` / `comparator.json`):

- **Theorems 1, 3, 4 and Proposition 2:** Exact closed-form count $\phi(n, q)$ of $n \times n$ involutory Toeplitz matrices ($T^2 = I$) over any finite field $\mathbb{F}_q$ ($q = p^k$, $n \ge 1$), covering odd $q$ (Theorem 1, with the $p \mid n$ Frobenius inseparability reduction in Proposition 2), even $q$ with even $n$ (Theorem 3), and even $q$ with odd $n$ (Theorem 4).
- **Corollaries 5–7:** Resolution of Conjecture 3.2 of Kucerovsky, Mousavand, and Sarraf (2016), $\phi(2t, 2) = 3 \cdot 2^t - 2$ (Corollary 5) and its recurrence $\phi(2(t+1), 2) = 2\phi(2t, 2) + 2$ (Corollary 6), plus independent recovery of their Theorem 3.1(i) for odd binary sizes (Corollary 7).
- **Theorems 8–10 and Corollaries 11–15:** Explicit prime-size formulas for odd $q$ in terms of $\operatorname{ord}_\ell(q)$ (Theorems 8–10), small-size extensions $n \in \{2, 3, 4\}$ to all odd prime powers (Corollaries 11–13), and the exact $n = 5$ count and breakdown of the extrapolated pattern $2^{n-2}(q-1)+2$ for every odd prime power $q$ (Corollaries 14–15).
- **Proposition 16 and Corollary 17:** Idempotent Toeplitz count $\iota(n, q) = 2 + \sum_{\theta \in \mathbb{F}_q^\times} (2^{r_n(\theta)} - 2)$ in every characteristic (Proposition 16), and $\iota(n, q) = \phi(n, q)$ for odd $q$ (Corollary 17).

In addition to the 17 compared main results, the underlying `ToeplitzInvolutionCounts` library also proves all 7 supporting statements of the companion preprint (Lemmas 19, 20, 22, and 23 and Propositions 21, 25, and 26, including `KmsRemark.lean` and `MdsTwo.lean`), totaling 24 of 24 companion-preprint formal statements and 198 of 198 public theorems verified in `ToeplitzInvolutionCounts/Verify.lean` with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Quot.sound, Classical.choice}` only. Library modules use the Lean 4.35 module system (`module`, `public import`, `@[expose] public section`); all theorem statements and proof bodies match the companion preprint's verified Lean closure.

## Build and Check

```bash
lake build
lake env lean ToeplitzInvolutionCounts/Verify.lean
```

## Prior Work and Antecedents

- **Dan Kucerovsky, Kaveh Mousavand, and Aydin Sarraf**, *"On some properties of Toeplitz matrices"* (`doi:10.1080/23311835.2016.1154705`) — Primary problem origin (read in full in the corrected online version). This package independently proves Theorem 3.1(i)-(iii) (binary odd sizes and small prime-field cases, extended here to all prime powers q = p^w), settles Conjecture 3.2 (phi(2t, 2) = 3...
- **Mohammed Elhassani Charkani and Joël Kabore**, *"Primitive idempotents and constacyclic codes over finite chain rings"* (`arXiv:1908.07368`) — Read in full (arXiv:1908.07368, Section 3, Theorem 3.1 and Proposition 3.1). Theorem 3.1 and Proposition 3.1 imply the finite-field count of idempotents via subset sums of primitive orthogonal idempotents. In IdempotentPoly.lean, this package independently...
- **Muhammad Ahsan Khan and Dan Timotin**, *"Algebras of block Toeplitz matrices with commuting entries"* (`arXiv:1811.04252`) — Read in full (arXiv:1811.04252v2). Section 2 recalls Shalom's classification of maximal scalar Toeplitz algebras over C. Example 2.3(2) identifies the triangular cases. Lemma 3.1(i) recalls the block product criterion. Applying its scalar form to a square...
- **Tamir Shalom**, *"On algebras of Toeplitz matrices"* (`doi:10.1016/0024-3795(87)90345-4`) — Original classification of maximal scalar Toeplitz algebras Pi_alpha over C (credited secondhand via Khan and Timotin arXiv:1811.04252, read in full; publisher PDF returned HTTP 403 and primary text remains unread).
- **OEIS Foundation Inc.**, *"OEIS A033484"* (`https://oeis.org/A033484`) — Numerical sequence 3 * 2^t - 2 matching phi(2t, 2); inspected in full, no Toeplitz involution attribution.
- **OEIS Foundation Inc.**, *"OEIS A000225"* (`https://oeis.org/A000225`) — Mersenne numbers 2^(t+1) - 1 matching phi(2t+1, 2); inspected in full, no Toeplitz involution attribution.

## Provenance and Review Status

AI systems generated and checked this formalization. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
