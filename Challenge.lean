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
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Palomar Challenge Specification: `toeplitz-involution-counts`

Self-contained challenge specification for all 17 of 17 main results (including
all 16 of 16 abstract claims) of *Exact Enumeration of Involutory Toeplitz
Matrices over Finite Fields*
(`https://mathdiscoveries.org/results/toeplitz-involution-counts`), settling
Conjecture 3.2 of Kucerovsky, Mousavand, and Sarraf (2016) and establishing the
exact involution count `φ(n, q)` and idempotent count `ι(n, q)` over every
finite field `𝔽_q` and size `n ≥ 1`.

Generated and checked by AI systems.
No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCountsChallenge

/-! ### Core definitions -/

/-- `T` is Toeplitz: constant along every descending diagonal (`i - j = k - l`). -/
def IsToeplitz {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, (i : ℕ) + (l : ℕ) = (k : ℕ) + (j : ℕ) → T i j = T k l

open Classical in
/-- `φ(n, q)`: number of `n × n` involutory Toeplitz matrices over `F` (`T ^ 2 = 1`). -/
noncomputable def involutionCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = 1).card

open Classical in
/-- `ι(n, q)`: number of `n × n` idempotent Toeplitz matrices over `F` (`T ^ 2 = T`). -/
noncomputable def idempotentCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = T).card

open Classical in
/-- Number of distinct monic irreducible factors of `f ∈ F[X]`. -/
noncomputable def numMonicIrreducibleFactors {F : Type*} [Field F] (f : F[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

/-! ### Compared main results (17 of 17 main results; 16 of 16 abstract claims) -/

/-- Theorem 1: exact count `φ(n, q)` for odd prime powers `q` and `n ≥ 1`. -/
theorem involutionCount_of_odd (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    (involutionCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) := by
  sorry

/-- Proposition 2: Frobenius reduction of `x ^ n - θ` to squarefree `x ^ m - β` for `p ∣ n`. -/
theorem xPow_sub_C_inseparable (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (n a m : ℕ) (hn : 1 ≤ n)
    (hnm : n = ringChar F ^ a * m) (hm : ¬ ringChar F ∣ m) (θ : F) (hθ : θ ≠ 0) :
    (∃! β : F, β ^ (ringChar F ^ a) = θ) ∧
      ∀ β : F, β ^ (ringChar F ^ a) = θ →
        β ≠ 0 ∧ X ^ n - C θ = (X ^ m - C β) ^ (ringChar F ^ a) ∧
          Squarefree (X ^ m - C β) ∧
          numMonicIrreducibleFactors (X ^ n - C θ) =
            numMonicIrreducibleFactors (X ^ m - C β) := by
  sorry

/-- Theorem 3: exact count `φ(2t, q) = (q + 1) q ^ t - q` for even `q` and even `n = 2t`. -/
theorem involutionCount_of_even_of_even (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (hn : 1 ≤ n)
    (ht : n = 2 * t) :
    (involutionCount F n : ℤ) =
        2 * (q : ℤ) ^ t - 1 + ((q : ℤ) - 1) * ((q : ℤ) ^ t - 1) ∧
      (involutionCount F n : ℤ) = ((q : ℤ) + 1) * (q : ℤ) ^ t - (q : ℤ) := by
  sorry

/-- Theorem 4: exact count `φ(2t + 1, q) = 2 q ^ t - 1` for even `q` and odd `n = 2t + 1`. -/
theorem involutionCount_of_even_of_odd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 * (q : ℤ) ^ t - 1 := by
  sorry

/-- Corollary 5 (Conjecture 3.2 of Kucerovsky, Mousavand, and Sarraf 2016): `φ(2t, 2) = 3 · 2^t - 2`. -/
theorem involutionCount_two_of_even (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t) (ht1 : 1 ≤ t) :
    (involutionCount F n : ℤ) = 3 * 2 ^ t - 2 := by
  sorry

/-- Corollary 6: binary even recurrence `φ(2, 2) = 4` and `φ(2(t+1), 2) = 2 φ(2t, 2) + 2`. -/
theorem involutionCount_two_recurrence (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) :
    involutionCount F 2 = 4 ∧
      ∀ t : ℕ, 1 ≤ t → involutionCount F (2 * (t + 1)) = 2 * involutionCount F (2 * t) + 2 := by
  sorry

/-- Corollary 7 (KMS Theorem 3.1(i)): binary odd sizes `φ(2t + 1, 2) = 2 ^ (t + 1) - 1`. -/
theorem involutionCount_two_of_odd (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 ^ (t + 1) - 1 := by
  sorry

/-- Theorem 8: for odd `q` and `ℓ = p`, `r_p(θ) = 1` and `φ(p, q) = 2`. -/
theorem involutionCount_char (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ = ringChar F) :
    (∀ θ : F, θ ≠ 0 → numMonicIrreducibleFactors (X ^ ℓ - C θ) = 1) ∧
      involutionCount F ℓ = 2 := by
  sorry

/-- Theorem 9: for odd `q` and prime `ℓ ≠ p` with `q = ℓ k + 1`, `φ(ℓ, q) = 2 + k(2^ℓ - 2)`. -/
theorem involutionCount_prime_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (k : ℕ) (hk : q = ℓ * k + 1) :
    (involutionCount F ℓ : ℤ) = 2 + (k : ℤ) * (2 ^ ℓ - 2) := by
  sorry

/-- Theorem 10: for odd `q`, prime `ℓ ≠ p` with `ℓ ∤ q - 1`, `o = ord_ℓ(q)`, `ℓ = os + 1`. -/
theorem involutionCount_prime_not_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (hndvd : ¬ (ℓ : ℤ) ∣ (q : ℤ) - 1) (o : ℕ)
    (ho : o = orderOf (q : ZMod ℓ)) (s : ℕ) (hs : ℓ = o * s + 1) :
    (involutionCount F ℓ : ℤ) = 2 + ((q : ℤ) - 1) * (2 ^ (1 + s) - 2) := by
  sorry

/-- Corollary 11: for odd `q`, `φ(2, q) = q + 1`. -/
theorem involutionCount_two_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 2 : ℤ) = (q : ℤ) + 1 := by
  sorry

/-- Corollary 12: for odd `q`, `φ(3, q) = 2q` if `p ≠ 3` and `2` if `p = 3`. -/
theorem involutionCount_three_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (ringChar F ≠ 3 → involutionCount F 3 = 2 * q) ∧
      (ringChar F = 3 → involutionCount F 3 = 2) := by
  sorry

/-- Corollary 13: for odd `q`, `φ(4, q) = 4q - 2`. -/
theorem involutionCount_four_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 4 : ℤ) = 4 * (q : ℤ) - 2 := by
  sorry

/-- Corollary 14: for odd `q`, explicit closed forms for `φ(5, q)` by residue mod `5`. -/
theorem involutionCount_five_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    ((q : ZMod 5) = 1 ∨ (q : ZMod 5) = -1 →
        (involutionCount F 5 : ℤ) = 6 * ((q : ℤ) - 1) + 2) ∧
      ((q : ZMod 5) = 2 ∨ (q : ZMod 5) = -2 →
        (involutionCount F 5 : ℤ) = 2 * ((q : ℤ) - 1) + 2) ∧
      (ringChar F = 5 → involutionCount F 5 = 2) := by
  sorry

/-- Corollary 15: breakdown of extrapolation `φ(5, q) ≠ 8(q - 1) + 2` for every odd prime power `q`. -/
theorem involutionCount_five_ne_extrapolation (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 5 : ℤ) ≠ 8 * ((q : ℤ) - 1) + 2 := by
  sorry

/-- Proposition 16: idempotent count `ι(n, q) = 2 + ∑_{θ ∈ F^×} (2 ^ {r_n(θ)} - 2)` for all `q`. -/
theorem idempotentCount_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) :
    (idempotentCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) := by
  sorry

/-- Corollary 17: odd-`q` involution–idempotent equality `ι(n, q) = φ(n, q)`. -/
theorem idempotentCount_eq_involutionCount_of_odd (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    idempotentCount F n = involutionCount F n := by
  sorry

end ToeplitzInvolutionCountsChallenge
