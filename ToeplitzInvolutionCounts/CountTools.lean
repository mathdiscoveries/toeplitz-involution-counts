/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.MasterCount
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Assembly helpers for the counting theorems

Glue shared by `Idempotents` and `EvenChar`: sums over `𝔽_q^×` as sums over the
nonzero elements, the quadratic `Q(T) = 0` form of `T ^ 2 = a T + b`, closure of
Toeplitz matrices under `a • T + b • 1`, the `1 × 1` case, and the parity of `q`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts.CountTools

/-- A sum over `Fˣ` is the sum over the nonzero elements of `F`. -/
theorem sum_units_eq_sum_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred fun θ : F => θ ≠ 0] (g : F → ℤ) :
    ∑ θ : Fˣ, g (θ : F) = ∑ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0), g θ := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_equiv (unitsEquivNeZero (G₀ := F)).symm (fun θ : {a : F // a ≠ 0} => g θ)
    (fun θ : Fˣ => g θ) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun θ : F => θ ≠ 0) (by simp)
    (fun θ : F => g θ)]
  rw [Finset.sum_filter]

/-- The quadratic polynomial `X ^ 2 - a X - b` evaluated at a matrix. -/
theorem aeval_quadratic {F : Type*} [Field F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F) (a b : F) :
    aeval T (X ^ 2 - C a * X - C b) = T ^ 2 - a • T - b • (1 : Matrix (Fin n) (Fin n) F) := by
  simp [Algebra.smul_def, Matrix.algebraMap_eq_diagonal]

theorem aeval_quadratic_eq_zero_iff {F : Type*} [Field F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (a b : F) :
    aeval T (X ^ 2 - C a * X - C b) = 0 ↔ T ^ 2 = a • T + b • (1 : Matrix (Fin n) (Fin n) F) := by
  rw [aeval_quadratic, sub_sub, sub_eq_zero]

theorem eval_quadratic_eq_zero_iff {F : Type*} [Field F] (c a b : F) :
    (X ^ 2 - C a * X - C b : F[X]).eval c = 0 ↔ c ^ 2 = a * c + b := by
  simp [sub_sub, sub_eq_zero]

/-- `1` is Toeplitz. -/
theorem isToeplitz_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    IsToeplitz (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j k l h
  simp only [Matrix.one_apply]
  have : (i = j) ↔ (k = l) := by
    rw [Fin.ext_iff, Fin.ext_iff]; omega
  by_cases hij : i = j
  · simp [hij, this.1 hij]
  · have hkl : ¬ k = l := fun h' => hij (this.2 h')
    simp [hij, hkl]

/-- Toeplitz matrices are closed under `T ↦ a • T + b • 1`. -/
theorem isToeplitz_smul_add_smul_one {R : Type*} [CommRing R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : IsToeplitz T) (a b : R) :
    IsToeplitz (a • T + b • (1 : Matrix (Fin n) (Fin n) R)) := by
  intro i j k l h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hT i j k l h, isToeplitz_one n i j k l h]

/-- Every `1 × 1` matrix is Toeplitz. -/
theorem isToeplitz_fin_one {R : Type*} (T : Matrix (Fin 1) (Fin 1) R) : IsToeplitz T :=
  fun i j k l _ => by rw [Subsingleton.elim i k, Subsingleton.elim j l]

open Classical in
/-- At `n = 1`, Toeplitz solutions of `T ^ 2 = a T + b` are scalar solutions. -/
theorem card_fin_one (F : Type*) [Field F] [Fintype F] (a b : F) :
    (Finset.univ.filter fun T : Matrix (Fin 1) (Fin 1) F =>
        IsToeplitz T ∧ T ^ 2 = a • T + b • (1 : Matrix (Fin 1) (Fin 1) F)).card =
      (Finset.univ.filter fun c : F => c ^ 2 = a * c + b).card := by
  refine Finset.card_bij (fun T _ => T 0 0) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    have := congrFun (congrFun hT.2 0) 0
    simpa [pow_two, Matrix.mul_apply] using this
  · intro T _ U _ h
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨Matrix.of fun _ _ => c, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨isToeplitz_fin_one _, ?_⟩
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [pow_two, Matrix.mul_apply] using hc

open Classical in
theorem card_ne_zero_eq (F : Type*) [Field F] [Fintype F] :
    (Finset.univ.filter fun θ : F => θ ≠ 0).card = Fintype.card F - 1 := by
  rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

theorem two_eq_zero_of_even (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) : (2 : F) = 0 := by
  have h : ringChar F = 2 := FiniteField.even_card_iff_char_two.2 (by
    rw [hcard]; exact Nat.even_iff.1 hq)
  have : CharP F 2 := h ▸ ringChar.charP F
  exact CharTwo.two_eq_zero

theorem two_ne_zero_of_odd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) : (2 : F) ≠ 0 := by
  intro h2
  have hc : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by exact_mod_cast h2)
  have h : ringChar F = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hc with h | h
    · exact absurd h (CharP.ringChar_ne_one)
    · exact h
  have := FiniteField.even_card_iff_char_two.1 h
  rw [hcard] at this
  exact (Nat.not_even_iff_odd.2 hq) (Nat.even_iff.2 this)

end ToeplitzInvolutionCounts.CountTools
