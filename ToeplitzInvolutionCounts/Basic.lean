/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Defs
public import ToeplitzInvolutionCounts.PolyCoeffs
public import ToeplitzInvolutionCounts.ProductCriterion
public import ToeplitzInvolutionCounts.LineClassification
public import ToeplitzInvolutionCounts.ShiftAlgebra
public import ToeplitzInvolutionCounts.MasterCount
public import ToeplitzInvolutionCounts.IdempotentPoly
public import ToeplitzInvolutionCounts.EvenPoly
public import ToeplitzInvolutionCounts.Inseparable
public import ToeplitzInvolutionCounts.FiniteFieldTools
public import ToeplitzInvolutionCounts.CountTools
public import ToeplitzInvolutionCounts.Idempotents
public import ToeplitzInvolutionCounts.OddChar
public import ToeplitzInvolutionCounts.EvenChar
public import ToeplitzInvolutionCounts.PrimeSize
public import ToeplitzInvolutionCounts.SmallSizes

/-!
# Involutory Toeplitz matrices over `𝔽_q` (`ToeplitzInvolutionCounts`)

Entry point collecting every proof module. The 32 theorems of the
historical frozen specification (an internal audit file of 32 theorems and
nine definitions, not shipped in this export; the published `Challenge.lean` compares a selection of 17 of
those theorems and four of the definitions) are proved, with identical
names and types, in:

* `ProductCriterion` — Definition 1 forms, Lemma 1;
* `LineClassification` — Lemma 2(1), 2(2), `𝒞_0 = ℒ`;
* `ShiftAlgebra` — Lemma 3;
* `MasterCount` — Lemma 2(3) and the master decomposition;
* `Inseparable`, `OddChar` — Theorem 1(a);
* `EvenChar` — Theorem 1(b), 1(c), Corollary 1, the `(3, 2)` and `(3, 4)` restrictions;
* `PrimeSize` — Theorem 2; `SmallSizes` — Corollary 2;
* `Idempotents` — Proposition 1.

Generated and checked by AI systems.
-/
