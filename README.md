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

In addition to the 17 compared main results, the underlying `ToeplitzInvolutionCounts` implementation library also proves all 7 supporting statements of the companion preprint (Lemmas 19, 20, 22, and 23 and Propositions 21, 25, and 26, including `KmsRemark.lean` and `MdsTwo.lean`), totaling 24 of 24 companion-preprint formal statements. Locally, `ToeplitzInvolutionCounts/Verify.lean` and `ToeplitzInvolutionCounts/receipt.json` audit 198 explicitly listed declarations in the implementation library with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Quot.sound, Classical.choice}` only (`Verify.lean` does not import `Solution.lean` and `receipt.json` does not bind `Solution.lean`; `Solution.lean` is a thin wrapper discharging all 17 `Challenge.lean` targets directly from those audited library theorems, while `Challenge.lean` holds 17 intentional `sorry` placeholders for Palomar Comparator verification). Library modules use the Lean 4.35 module system (`module`, `public import`, `@[expose] public section`); all theorem statements and proof bodies match the companion preprint's verified Lean closure.

## Build and Check

```bash
lake build
lake env lean ToeplitzInvolutionCounts/Verify.lean
```

## Prior Work and Antecedents

- **Dan Kucerovsky, Kaveh Mousavand, and Aydin Sarraf**, *"On some properties of Toeplitz matrices"* (`doi:10.1080/23311835.2016.1154705`) — Primary problem origin (read in full in the corrected online version). It poses Conjecture 3.2 (`phi(2t, 2) = 3 * 2^t - 2`), which this package proves (Corollary 5), proves Theorem 3.1(i)–(ii), and states the correct final count `2p` in Theorem 3.1(iii) for `n = 3` and odd primes `p >= 5`, although its `n = 3` proof has a gap for `p >= 7` (the reduced equation `t_0^2 + 2 t_1 t_{-1} = 1` has `(p - 3)(p - 1)` nonzero triples — 24 rather than 12 at `p = 7` — and two explicit corner completions fail `T^2 = I`). This package gives an independent Lean proof of those cases extended to all prime powers `q = p^w`, documents and repairs the `n = 3` gap in `ToeplitzInvolutionCounts/KmsRemark.lean` (Proposition 25, `kms_n3_breakdown`), and also proves Theorem 2.1 (product criterion) inside the underlying library.
- **Mohammed Elhassani Charkani and Joël Kabore**, *"Primitive idempotents and constacyclic codes over finite chain rings"* (`arXiv:1908.07368`) — Read in full (`arXiv:1908.07368`, Section 3, Theorem 3.1 and Proposition 3.1). Theorem 3.1 and Proposition 3.1 imply the finite-field count of idempotents via subset sums of primitive orthogonal idempotents. In `IdempotentPoly.lean`, this package independently proves the same count by a CRT bijection with subsets of primary factors. The sum across Toeplitz algebras in Proposition 16 is proved in the companion preprint.
- **Muhammad Ahsan Khan and Dan Timotin**, *"Algebras of block Toeplitz matrices with commuting entries"* (`arXiv:1811.04252`) — Read in full (`arXiv:1811.04252v2`). Section 2 recalls Shalom's classification of maximal scalar Toeplitz algebras over `C`. Example 2.3(2) identifies the triangular cases. Lemma 3.1(i) recalls the block product criterion. Applying its scalar form to a square gives the arbitrary-field criterion in companion Lemma 20, formalized as `ToeplitzInvolutionCounts.isToeplitz_sq_iff`. Their own block-Toeplitz classifications (Theorem 4.5, Sections 5–7) are outside this package.
- **Tamir Shalom**, *"On algebras of Toeplitz matrices"* (`doi:10.1016/0024-3795(87)90345-4`) — Original classification of maximal scalar Toeplitz algebras Pi_alpha over C (credited secondhand via Khan and Timotin arXiv:1811.04252, read in full; publisher PDF returned HTTP 403 and primary text remains unread).
- **OEIS Foundation Inc.**, *"OEIS A033484"* (`https://oeis.org/A033484`) — Numerical sequence 3 * 2^t - 2 matching phi(2t, 2); inspected in full, no Toeplitz involution attribution.
- **OEIS Foundation Inc.**, *"OEIS A000225"* (`https://oeis.org/A000225`) — Mersenne numbers 2^(t+1) - 1 matching phi(2t+1, 2); inspected in full, no Toeplitz involution attribution.

## Provenance and Review Status

AI systems generated and checked this formalization. No human mathematician has yet refereed the proof. Locally, the Lean 4 kernel checked the implementation library (`lake build` and `ToeplitzInvolutionCounts/Verify.lean`, 198 explicitly listed declarations), and a kernel-level comparison against the frozen specification is recorded in `ToeplitzInvolutionCounts/receipt.json` (which binds the implementation library, not `Solution.lean`). Palomar's independent build, Comparator check of `Solution.lean` against `Challenge.lean`, and automated editorial review take place only after registry submission and have not yet run on this revision.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
