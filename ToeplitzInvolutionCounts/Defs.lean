/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Definitions (verbatim copy of the nine frozen-specification definitions)

The historical frozen specification (an internal audit file of 32 theorems and
nine definitions, not shipped in this export; the published `Challenge.lean` compares a selection of 17 of
those theorems and four of the definitions)
cannot be imported by the proof modules (its theorems are `sorry`), so the nine custom
definitions are copied here character for character; the kernel-`Expr`
comparator checks that they agree.
Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

/-! ## Definitions -/

/-- **Definition 1 (Toeplitz).** `T` is constant along every diagonal:
`T i j = T k l` whenever `i - j = k - l`, written without subtraction as
`i + l = k + j`. The theorem `isToeplitz_iff_exists_coeff` proves this is the
report's `T i j = c (i - j)` form, and `isToeplitz_iff_shift` the report's
`T (i+1) (j+1) = T i j` form. -/
def IsToeplitz {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, (i : ℕ) + (l : ℕ) = (k : ℕ) + (j : ℕ) → T i j = T k l

/-- The Toeplitz matrix `(c (i - j))_{0 ≤ i, j ≤ n - 1}` of a diagonal
sequence `c : ℤ → R` (only `c d` for `-(n-1) ≤ d ≤ n-1` is read). -/
def toeplitzMatrix {R : Type*} (n : ℕ) (c : ℤ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => c ((i : ℤ) - (j : ℤ))

/-- **𝒰 (upper triangular Toeplitz).** Toeplitz with `c_d = 0` for
`1 ≤ d ≤ n - 1`, i.e. every entry strictly below the diagonal (`j < i`)
vanishes. -/
def IsUpperTriangularToeplitz {R : Type*} [Zero R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) : Prop :=
  IsToeplitz T ∧ ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → T i j = 0

/-- **ℒ (lower triangular Toeplitz).** Toeplitz with `c_{-d} = 0` for
`1 ≤ d ≤ n - 1`, i.e. every entry strictly above the diagonal (`i < j`)
vanishes. -/
def IsLowerTriangularToeplitz {R : Type*} [Zero R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) : Prop :=
  IsToeplitz T ∧ ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → T i j = 0

/-- **𝒞_θ (θ-circulant).** Toeplitz with `c_{d-n} = θ * c_d` for
`1 ≤ d ≤ n - 1`. The entry `T i j` carries `c_{i-j}` and `T k l` carries
`c_{k-l}`; the condition `i + n + l = k + j` says `i - j = (k - l) - n`, and
it forces `1 ≤ k - l ≤ n - 1`, every such `d = k - l` being realised by
`(i, j, k, l) = (0, n - d, d, 0)`. For `θ = 0` this is ℒ
(`isThetaCirculant_zero_iff`), the report's convention `𝒞_0 := ℒ`. -/
def IsThetaCirculant {R : Type*} [Mul R] {n : ℕ} (θ : R)
    (T : Matrix (Fin n) (Fin n) R) : Prop :=
  IsToeplitz T ∧
    ∀ i j k l : Fin n, (i : ℕ) + n + (l : ℕ) = (k : ℕ) + (j : ℕ) → T i j = θ * T k l

/-- **The θ-shift matrix `Z_θ` (Lemma 3).** `(Z_θ) i j = 1` if `i = j + 1`,
`θ` if `i = 0` and `j = n - 1`, and `0` otherwise. (For `n = 1` this is the
`1 × 1` matrix `(θ)`.) -/
def shiftMatrix {R : Type*} [Zero R] [One R] (n : ℕ) (θ : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1
    else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then θ else 0

open Classical in
/-- **φ(n, q).** The number of `n × n` Toeplitz matrices `T` over `F` with
`T ^ 2 = 1` (the identity is counted). -/
noncomputable def involutionCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = 1).card

open Classical in
/-- **ι(n, q).** The number of `n × n` Toeplitz matrices `T` over `F` with
`T ^ 2 = T`. -/
noncomputable def idempotentCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = T).card

open Classical in
/-- The number of distinct monic irreducible factors of `f` in `F[X]`: the
distinct members of Mathlib's `normalizedFactors`, which over a field are the
monic irreducible factors. `r_n(θ)` of the report is
`numMonicIrreducibleFactors (X ^ n - C θ)`. -/
noncomputable def numMonicIrreducibleFactors {F : Type*} [Field F] (f : F[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

end ToeplitzInvolutionCounts
