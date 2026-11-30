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

import ToeplitzInvolutionCounts

/-!
# Palomar Solution Module: `toeplitz-involution-counts`

Discharges all 17 of 17 main results of `Challenge.lean` via the pure-kernel
`ToeplitzInvolutionCounts` library (zero `sorry`, zero `native_decide`,
standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only).

Generated and checked by AI systems.
No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCountsChallenge

/-! ### Core definitions (identical to `Challenge.lean` and `ToeplitzInvolutionCounts.Defs`) -/

def IsToeplitz {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, (i : ℕ) + (l : ℕ) = (k : ℕ) + (j : ℕ) → T i j = T k l

open Classical in
noncomputable def involutionCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = 1).card

open Classical in
noncomputable def idempotentCount (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsToeplitz T ∧ T ^ 2 = T).card

open Classical in
noncomputable def numMonicIrreducibleFactors {F : Type*} [Field F] (f : F[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

/-! ### Proofs discharging all 17 main results -/

theorem involutionCount_of_odd (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    (involutionCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) :=
  ToeplitzInvolutionCounts.involutionCount_of_odd F q hcard hq n hn

theorem xPow_sub_C_inseparable (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (n a m : ℕ) (hn : 1 ≤ n)
    (hnm : n = ringChar F ^ a * m) (hm : ¬ ringChar F ∣ m) (θ : F) (hθ : θ ≠ 0) :
    (∃! β : F, β ^ (ringChar F ^ a) = θ) ∧
      ∀ β : F, β ^ (ringChar F ^ a) = θ →
        β ≠ 0 ∧ X ^ n - C θ = (X ^ m - C β) ^ (ringChar F ^ a) ∧
          Squarefree (X ^ m - C β) ∧
          numMonicIrreducibleFactors (X ^ n - C θ) =
            numMonicIrreducibleFactors (X ^ m - C β) :=
  ToeplitzInvolutionCounts.xPow_sub_C_inseparable F q hcard hq n a m hn hnm hm θ hθ

theorem involutionCount_of_even_of_even (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (hn : 1 ≤ n)
    (ht : n = 2 * t) :
    (involutionCount F n : ℤ) =
        2 * (q : ℤ) ^ t - 1 + ((q : ℤ) - 1) * ((q : ℤ) ^ t - 1) ∧
      (involutionCount F n : ℤ) = ((q : ℤ) + 1) * (q : ℤ) ^ t - (q : ℤ) :=
  ToeplitzInvolutionCounts.involutionCount_of_even_of_even F q hcard hq n t hn ht

theorem involutionCount_of_even_of_odd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 * (q : ℤ) ^ t - 1 :=
  ToeplitzInvolutionCounts.involutionCount_of_even_of_odd F q hcard hq n t ht

theorem involutionCount_two_of_even (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t) (ht1 : 1 ≤ t) :
    (involutionCount F n : ℤ) = 3 * 2 ^ t - 2 :=
  ToeplitzInvolutionCounts.involutionCount_two_of_even F hcard n t ht ht1

theorem involutionCount_two_recurrence (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) :
    involutionCount F 2 = 4 ∧
      ∀ t : ℕ, 1 ≤ t → involutionCount F (2 * (t + 1)) = 2 * involutionCount F (2 * t) + 2 :=
  ToeplitzInvolutionCounts.involutionCount_two_recurrence F hcard

theorem involutionCount_two_of_odd (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 ^ (t + 1) - 1 :=
  ToeplitzInvolutionCounts.involutionCount_two_of_odd F hcard n t ht

theorem involutionCount_char (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ = ringChar F) :
    (∀ θ : F, θ ≠ 0 → numMonicIrreducibleFactors (X ^ ℓ - C θ) = 1) ∧
      involutionCount F ℓ = 2 :=
  ToeplitzInvolutionCounts.involutionCount_char F q hcard hq ℓ hℓ hℓp

theorem involutionCount_prime_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (k : ℕ) (hk : q = ℓ * k + 1) :
    (involutionCount F ℓ : ℤ) = 2 + (k : ℤ) * (2 ^ ℓ - 2) :=
  ToeplitzInvolutionCounts.involutionCount_prime_dvd F q hcard hq ℓ hℓ hℓp k hk

theorem involutionCount_prime_not_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (hndvd : ¬ (ℓ : ℤ) ∣ (q : ℤ) - 1) (o : ℕ)
    (ho : o = orderOf (q : ZMod ℓ)) (s : ℕ) (hs : ℓ = o * s + 1) :
    (involutionCount F ℓ : ℤ) = 2 + ((q : ℤ) - 1) * (2 ^ (1 + s) - 2) :=
  ToeplitzInvolutionCounts.involutionCount_prime_not_dvd F q hcard hq ℓ hℓ hℓp hndvd o ho s hs

theorem involutionCount_two_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 2 : ℤ) = (q : ℤ) + 1 :=
  ToeplitzInvolutionCounts.involutionCount_two_size F q hcard hq

theorem involutionCount_three_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (ringChar F ≠ 3 → involutionCount F 3 = 2 * q) ∧
      (ringChar F = 3 → involutionCount F 3 = 2) :=
  ToeplitzInvolutionCounts.involutionCount_three_size F q hcard hq

theorem involutionCount_four_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 4 : ℤ) = 4 * (q : ℤ) - 2 :=
  ToeplitzInvolutionCounts.involutionCount_four_size F q hcard hq

theorem involutionCount_five_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    ((q : ZMod 5) = 1 ∨ (q : ZMod 5) = -1 →
        (involutionCount F 5 : ℤ) = 6 * ((q : ℤ) - 1) + 2) ∧
      ((q : ZMod 5) = 2 ∨ (q : ZMod 5) = -2 →
        (involutionCount F 5 : ℤ) = 2 * ((q : ℤ) - 1) + 2) ∧
      (ringChar F = 5 → involutionCount F 5 = 2) :=
  ToeplitzInvolutionCounts.involutionCount_five_size F q hcard hq

theorem involutionCount_five_ne_extrapolation (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 5 : ℤ) ≠ 8 * ((q : ℤ) - 1) + 2 :=
  ToeplitzInvolutionCounts.involutionCount_five_ne_extrapolation F q hcard hq

theorem idempotentCount_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) :
    (idempotentCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) :=
  ToeplitzInvolutionCounts.idempotentCount_eq F n hn

theorem idempotentCount_eq_involutionCount_of_odd (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    idempotentCount F n = involutionCount F n :=
  ToeplitzInvolutionCounts.idempotentCount_eq_involutionCount_of_odd F q hcard hq n hn

end ToeplitzInvolutionCountsChallenge
