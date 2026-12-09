/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

/-!
# Sanity theorems for the frozen specification

Named theorems only, every proof complete and kernel-checked:
* one non-vacuity theorem per specification theorem, whose type is
  `∃ b₁, …, ∃ bₙ, True` over every binder, hypotheses included (the
  canonical proposition of the pure-kernel audit, with `Type`
  instantiating `Type u_1`);
* for each of the ten custom definitions, affirmative theorems (ground
  truth) and negative theorems (planted mutants it rejects).

Witness fields: `ZMod 2` (`q = 2`), `ZMod 3` (`q = 3`, characteristic 3) and
`GaloisField 2 2` (`q = 4`).

Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

/-! ## Non-vacuity of internal frozen-specification theorems -/

theorem isToeplitz_iff_exists_coeff_nonvacuous :
    ∃ R : Type, ∃ _ : Nonempty R, ∃ n : ℕ, ∃ _ : Matrix (Fin n) (Fin n) R, True :=
  ⟨ZMod 2, inferInstance, 1, 1, trivial⟩

theorem isToeplitz_iff_shift_nonvacuous :
    ∃ R : Type, ∃ n : ℕ, ∃ _ : Matrix (Fin n) (Fin n) R, True :=
  ⟨ZMod 2, 1, 1, trivial⟩

theorem toeplitz_mul_isToeplitz_iff_nonvacuous :
    ∃ R : Type, ∃ _ : CommRing R, ∃ n : ℕ, ∃ _ : 1 ≤ n,
      ∃ _ : ℤ → R, ∃ _ : ℤ → R, True :=
  ⟨ZMod 2, inferInstance, 2, by norm_num, fun _ => 0, fun _ => 1, trivial⟩

theorem isThetaCirculant_zero_iff_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : Matrix (Fin n) (Fin n) F, True :=
  ⟨ZMod 2, inferInstance, 2, 1, trivial⟩

theorem isToeplitz_sq_iff_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 2 ≤ n,
      ∃ T : Matrix (Fin n) (Fin n) F, ∃ _ : IsToeplitz T, True :=
  ⟨ZMod 2, inferInstance, 2, le_rfl, toeplitzMatrix 2 fun _ => 1,
    fun i j k l h => by simp only [toeplitzMatrix, Matrix.of_apply], trivial⟩

theorem upper_and_lower_iff_scalar_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 2 ≤ n,
      ∃ _ : Matrix (Fin n) (Fin n) F, True :=
  ⟨ZMod 2, inferInstance, 2, le_rfl, 1, trivial⟩

theorem upper_and_circulant_iff_scalar_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 2 ≤ n, ∃ θ : F, ∃ _ : θ ≠ 0,
      ∃ _ : Matrix (Fin n) (Fin n) F, True :=
  ⟨ZMod 3, inferInstance, 2, le_rfl, 1, one_ne_zero, 1, trivial⟩

theorem lower_and_circulant_iff_scalar_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 2 ≤ n, ∃ θ : F, ∃ _ : θ ≠ 0,
      ∃ _ : Matrix (Fin n) (Fin n) F, True :=
  ⟨ZMod 3, inferInstance, 2, le_rfl, 1, one_ne_zero, 1, trivial⟩

theorem circulant_and_circulant_iff_scalar_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 2 ≤ n, ∃ θ : F, ∃ θ' : F,
      ∃ _ : θ ≠ 0, ∃ _ : θ' ≠ 0, ∃ _ : θ ≠ θ',
        ∃ _ : Matrix (Fin n) (Fin n) F, True :=
  ⟨ZMod 3, inferInstance, 2, le_rfl, 1, 2, by decide, by decide, by decide, 1,
    trivial⟩

theorem card_upper_lower_circulant_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ n : ℕ, ∃ _ : 2 ≤ n, True :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, ZMod.card 2, 2, le_rfl, trivial⟩

theorem card_toeplitz_sq_toeplitz_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ n : ℕ, ∃ _ : 2 ≤ n, True :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, ZMod.card 2, 2, le_rfl, trivial⟩

theorem shiftMatrix_aeval_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ _ : F, True :=
  ⟨ZMod 2, inferInstance, 1, le_rfl, 1, trivial⟩

theorem transpose_lower_upper_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨ZMod 2, inferInstance, 1, le_rfl, trivial⟩

theorem involutionCount_of_odd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, 3, ZMod.card 3,
    ⟨1, rfl⟩, 1, le_rfl, trivial⟩

theorem xPow_sub_C_inseparable_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ n : ℕ, ∃ a : ℕ, ∃ m : ℕ,
        ∃ _ : 1 ≤ n, ∃ _ : n = ringChar F ^ a * m, ∃ _ : ¬ ringChar F ∣ m,
          ∃ θ : F, ∃ _ : θ ≠ 0, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, 1, 0, 1,
    le_rfl, by simp, by rw [ZMod.ringChar_zmod_n]; decide, 1, one_ne_zero,
    trivial⟩

theorem involutionCount_of_even_of_even_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Even q, ∃ n : ℕ, ∃ t : ℕ,
        ∃ _ : 1 ≤ n, ∃ _ : n = 2 * t, True :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, ZMod.card 2, ⟨1, rfl⟩, 2, 1,
    by norm_num, rfl, trivial⟩

theorem involutionCount_of_even_of_odd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Even q, ∃ n : ℕ, ∃ t : ℕ,
        ∃ _ : n = 2 * t + 1, True :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, ZMod.card 2, ⟨1, rfl⟩, 1, 0, rfl,
    trivial⟩

theorem involutionCount_two_of_even_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 2,
      ∃ n : ℕ, ∃ t : ℕ, ∃ _ : n = 2 * t, ∃ _ : 1 ≤ t, True :=
  ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, 2, 1, rfl, le_rfl,
    trivial⟩

theorem involutionCount_two_recurrence_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 2,
      True :=
  ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, trivial⟩

theorem involutionCount_two_of_odd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 2,
      ∃ n : ℕ, ∃ t : ℕ, ∃ _ : n = 2 * t + 1, True :=
  ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, 1, 0, rfl, trivial⟩

theorem involutionCount_char_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ ℓ : ℕ, ∃ _ : ℓ.Prime,
        ∃ _ : ℓ = ringChar F, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, 3,
    Nat.prime_three, (ZMod.ringChar_zmod_n 3).symm, trivial⟩

theorem involutionCount_prime_dvd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ ℓ : ℕ, ∃ _ : ℓ.Prime,
        ∃ _ : ℓ ≠ ringChar F, ∃ k : ℕ, ∃ _ : q = ℓ * k + 1, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, 2,
    Nat.prime_two, by rw [ZMod.ringChar_zmod_n]; decide, 1, rfl, trivial⟩

theorem involutionCount_prime_not_dvd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ ℓ : ℕ, ∃ _ : ℓ.Prime,
        ∃ _ : ℓ ≠ ringChar F, ∃ _ : ¬ (ℓ : ℤ) ∣ (q : ℤ) - 1, ∃ o : ℕ,
          ∃ _ : o = orderOf (q : ZMod ℓ), ∃ s : ℕ, ∃ _ : ℓ = o * s + 1,
            True := by
  have hord : orderOf ((3 : ℕ) : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  exact ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, 5,
    by norm_num, by rw [ZMod.ringChar_zmod_n]; decide, by decide, 4,
    hord.symm, 1, rfl, trivial⟩

theorem involutionCount_three_of_card_two_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 2,
      True :=
  ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, trivial⟩

theorem involutionCount_three_of_card_four_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 4,
      True :=
  letI := Fintype.ofFinite (GaloisField 2 2)
  ⟨GaloisField 2 2, inferInstance, inferInstance,
    by rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num,
    trivial⟩

theorem involutionCount_two_size_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, trivial⟩

theorem involutionCount_three_size_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, trivial⟩

theorem involutionCount_four_size_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, trivial⟩

theorem involutionCount_five_size_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, trivial⟩

theorem involutionCount_five_ne_extrapolation_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, trivial⟩

theorem idempotentCount_eq_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1, le_rfl, trivial⟩

theorem idempotentCount_eq_involutionCount_of_odd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ q : ℕ,
      ∃ _ : Fintype.card F = q, ∃ _ : Odd q, ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ZMod.card 3, ⟨1, rfl⟩, 1, le_rfl,
    trivial⟩

/-! ## `IsToeplitz` and `toeplitzMatrix` -/

/-- Every `toeplitzMatrix n c` is Toeplitz. -/
theorem isToeplitz_toeplitzMatrix {R : Type*} (n : ℕ) (c : ℤ → R) :
    IsToeplitz (toeplitzMatrix n c) := by
  intro i j k l h
  simp only [toeplitzMatrix, Matrix.of_apply]
  congr 1
  omega

/-- The identity matrix is Toeplitz. -/
theorem isToeplitz_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    IsToeplitz (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j k l h
  have hij : i = j ↔ k = l := by simp only [Fin.ext_iff]; omega
  simp only [Matrix.one_apply, hij]

/-- Mutant: a single `1` at `(0, 0)` breaks the main diagonal. -/
theorem not_isToeplitz_single :
    ¬ IsToeplitz !![(1 : ZMod 2), 0; 0, 0] := by
  intro h
  have := h 0 0 1 1 (by decide)
  simp at this

/-- `toeplitzMatrix 2 (d ↦ d)` over `ZMod 3` is `[[c₀, c₋₁], [c₁, c₀]]`. -/
theorem toeplitzMatrix_two_zmod_three :
    toeplitzMatrix 2 (fun d : ℤ => (d : ZMod 3)) = !![0, 2; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Mutant: that matrix is not the identity (its diagonal is `c₀ = 0`). -/
theorem toeplitzMatrix_two_zmod_three_ne_one :
    toeplitzMatrix 2 (fun d : ℤ => (d : ZMod 3)) ≠ 1 := by
  rw [toeplitzMatrix_two_zmod_three]
  decide

/-! ## `IsUpperTriangularToeplitz` and `IsLowerTriangularToeplitz` -/

theorem isUpperTriangularToeplitz_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    IsUpperTriangularToeplitz (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨isToeplitz_one n, fun i j h =>
    Matrix.one_apply_ne fun e => by rw [e] at h; omega⟩

theorem isLowerTriangularToeplitz_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    IsLowerTriangularToeplitz (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨isToeplitz_one n, fun i j h =>
    Matrix.one_apply_ne fun e => by rw [e] at h; omega⟩

/-- Mutant: a nonzero entry strictly below the diagonal. -/
theorem not_isUpperTriangularToeplitz_lower :
    ¬ IsUpperTriangularToeplitz !![(0 : ZMod 2), 0; 1, 0] := by
  intro h
  have := h.2 1 0 (by decide)
  simp at this

/-- Mutant: a nonzero entry strictly above the diagonal. -/
theorem not_isLowerTriangularToeplitz_upper :
    ¬ IsLowerTriangularToeplitz !![(0 : ZMod 2), 1; 0, 0] := by
  intro h
  have := h.2 0 1 (by decide)
  simp at this

/-! ## `shiftMatrix` and `IsThetaCirculant` -/

/-- `Z_θ` for `n = 2`, `θ = 2` over `ZMod 3` is `[[0, θ], [1, 0]]`. -/
theorem shiftMatrix_two_zmod_three :
    shiftMatrix 2 (2 : ZMod 3) = !![0, 2; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Mutant: `Z_1` over `ZMod 2` (the swap) is not the identity. -/
theorem shiftMatrix_two_zmod_two_ne_one :
    shiftMatrix 2 (1 : ZMod 2) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [shiftMatrix] at this

/-- `Z_2` is `2`-circulant over `ZMod 3`. -/
theorem isThetaCirculant_shiftMatrix_two_zmod_three :
    IsThetaCirculant (2 : ZMod 3) (shiftMatrix 2 2) := by
  rw [shiftMatrix_two_zmod_three, ← toeplitzMatrix_two_zmod_three]
  refine ⟨isToeplitz_toeplitzMatrix _ _, fun i j k l h => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (revert h; decide)

/-- Mutant: `Z_2` is not `1`-circulant (`c₋₁ = 2 ≠ 1 · c₁`). -/
theorem not_isThetaCirculant_one_shiftMatrix_two_zmod_three :
    ¬ IsThetaCirculant (1 : ZMod 3) (shiftMatrix 2 2) := by
  rw [shiftMatrix_two_zmod_three]
  intro h
  have := h.2 0 1 1 0 (by decide)
  revert this
  decide

/-- Mutant: an upper Toeplitz matrix with `c₋₁ = 1`, `c₁ = 0` is not
`1`-circulant over `ZMod 2`. -/
theorem not_isThetaCirculant_one_upper :
    ¬ IsThetaCirculant (1 : ZMod 2) !![0, 1; 0, 0] := by
  intro h
  have := h.2 0 1 1 0 (by decide)
  simp at this

/-! ## `involutionCount` and `idempotentCount` at `n = 1` -/

/-- Every `1 × 1` matrix is Toeplitz. -/
theorem isToeplitz_fin_one {R : Type*} (T : Matrix (Fin 1) (Fin 1) R) :
    IsToeplitz T := fun i j k l _ => by
  rw [Subsingleton.elim i k, Subsingleton.elim j l]

/-- `φ(1, q)` is the number of square roots of `1` in `F`. -/
theorem involutionCount_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    involutionCount F 1 = Fintype.card {a : F // a ^ 2 = 1} := by
  classical
  have hsq : ∀ T : Matrix (Fin 1) (Fin 1) F, (T ^ 2) 0 0 = T 0 0 ^ 2 := fun T => by
    simp [pow_two, Matrix.mul_apply]
  have heq : ∀ T : Matrix (Fin 1) (Fin 1) F, T = Matrix.of fun _ _ => T 0 0 := fun T => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.of_apply]
  rw [involutionCount, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun T => ⟨T.1 0 0, ?_⟩
      invFun := fun a => ⟨Matrix.of fun _ _ => a.1, isToeplitz_fin_one _, ?_⟩
      left_inv := fun T => Subtype.ext (heq T.1).symm
      right_inv := fun a => rfl }
  · rw [← hsq, T.2.2, Matrix.one_apply_eq]
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hsq]
    simpa using a.2

/-- `ι(1, q)` is the number of idempotents of `F`. -/
theorem idempotentCount_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    idempotentCount F 1 = Fintype.card {a : F // a ^ 2 = a} := by
  classical
  have hsq : ∀ T : Matrix (Fin 1) (Fin 1) F, (T ^ 2) 0 0 = T 0 0 ^ 2 := fun T => by
    simp [pow_two, Matrix.mul_apply]
  have heq : ∀ T : Matrix (Fin 1) (Fin 1) F, T = Matrix.of fun _ _ => T 0 0 := fun T => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.of_apply]
  rw [idempotentCount, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun T => ⟨T.1 0 0, ?_⟩
      invFun := fun a => ⟨Matrix.of fun _ _ => a.1, isToeplitz_fin_one _, ?_⟩
      left_inv := fun T => Subtype.ext (heq T.1).symm
      right_inv := fun a => rfl }
  · rw [← hsq, T.2.2]
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hsq]
    simpa using a.2

theorem involutionCount_zmod_two_one : involutionCount (ZMod 2) 1 = 1 := by
  rw [involutionCount_one]
  decide

theorem involutionCount_zmod_three_one : involutionCount (ZMod 3) 1 = 2 := by
  rw [involutionCount_one]
  decide

/-- Mutant: over `ZMod 2`, `1 = -1`, so `φ(1, 2)` is not `2`. -/
theorem involutionCount_zmod_two_one_ne_two :
    involutionCount (ZMod 2) 1 ≠ 2 := by
  rw [involutionCount_zmod_two_one]
  decide

theorem idempotentCount_zmod_two_one : idempotentCount (ZMod 2) 1 = 2 := by
  rw [idempotentCount_one]
  decide

/-- Mutant: `ι(1, 3)` counts `0` and `1`, not only the identity. -/
theorem idempotentCount_zmod_three_one_ne_one :
    idempotentCount (ZMod 3) 1 ≠ 1 := by
  rw [idempotentCount_one]
  decide

/-! ## `numMonicIrreducibleFactors` -/

/-- A linear polynomial `x - a` has exactly one monic irreducible factor. -/
theorem numMonicIrreducibleFactors_X_sub_C {F : Type*} [Field F] (a : F) :
    numMonicIrreducibleFactors (X - C a) = 1 := by
  classical
  unfold numMonicIrreducibleFactors
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
    (irreducible_X_sub_C a)]
  simp

theorem numMonicIrreducibleFactors_X_sub_one_zmod_three :
    numMonicIrreducibleFactors (X - C (1 : ZMod 3)) = 1 :=
  numMonicIrreducibleFactors_X_sub_C 1

/-- Mutant: `x - 1` over `ZMod 3` does not have two distinct factors. -/
theorem numMonicIrreducibleFactors_X_sub_one_zmod_three_ne_two :
    numMonicIrreducibleFactors (X - C (1 : ZMod 3)) ≠ 2 := by
  rw [numMonicIrreducibleFactors_X_sub_C]
  decide

/-- Non-vacuity witness for Proposition 26 (`mds_two_breakdown`): `ZMod 2` is a finite field. -/
theorem mds_two_breakdown_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, trivial⟩

/-- Affirmative test for `IsMDS2`: `[[1, 1], [1, 2]]` over `ZMod 3` has all entries and determinant nonzero. -/
theorem isMDS2_zmod_three_pos : IsMDS2 !![(1 : ZMod 3), 1; 1, 2] := by
  refine ⟨fun i j => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Mutant test for `IsMDS2`: `[[1, 1], [1, 1]]` over `ZMod 3` has zero determinant. -/
theorem isMDS2_zmod_three_neg : ¬ IsMDS2 !![(1 : ZMod 3), 1; 1, 1] := by
  rintro ⟨_, hdet⟩
  revert hdet
  decide

end ToeplitzInvolutionCounts
