/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.ProductCriterion

/-!
# Lemma 2 (line classification)

Toeplitz matrices with Toeplitz square lie in `𝒰 ∪ ℒ ∪ ⋃ 𝒞_θ`; pairwise intersections are scalar.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

namespace LineClassification

/-- `𝒞_θ` membership at the realising index `(i, j, i + n - j, 0)` of an
entry strictly above the diagonal. -/
theorem circ_above {R : Type*} [Mul R] {n : ℕ} {θ : R} {T : Matrix (Fin n) (Fin n) R}
    (hC : IsThetaCirculant θ T) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    T i j = θ * T ⟨(i : ℕ) + n - j, by omega⟩ ⟨0, by omega⟩ :=
  hC.2 _ _ _ _ (by simp only; omega)

/-- `𝒞_θ` membership at `(0, n - (i - j), i - j, 0)`, transported along the
diagonal of an entry `T i j` strictly below the diagonal. -/
theorem circ_below {R : Type*} [Mul R] {n : ℕ} {θ : R} {T : Matrix (Fin n) (Fin n) R}
    (hC : IsThetaCirculant θ T) (i j : Fin n) (hji : (j : ℕ) < (i : ℕ)) :
    T ⟨0, by omega⟩ ⟨n - ((i : ℕ) - j), by omega⟩ = θ * T i j := by
  rw [hC.2 _ _ ⟨(i : ℕ) - j, by omega⟩ ⟨0, by omega⟩ (by simp only; omega)]
  congr 1
  exact hC.1 _ _ _ _ (by simp only; omega)

/-- A Toeplitz matrix vanishing off the diagonal is scalar. -/
theorem eq_scalar_of_offDiag {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T)
    (hoff : ∀ i j : Fin n, i ≠ j → T i j = 0) :
    ∃ c : F, T = Matrix.scalar (Fin n) c := by
  refine ⟨T ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    exact hT _ _ _ _ (by simp)
  · exact hoff i j h

/-- Vanishing off the diagonal, stated by the two strict orders. -/
theorem offDiag_of_lt {F : Type*} [Field F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (hlo : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → T i j = 0)
    (hup : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → T i j = 0) :
    ∀ i j : Fin n, i ≠ j → T i j = 0 := by
  intro i j h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · exact hup i j h'
  · exact hlo i j h'

theorem scalar_apply_of_ne {F : Type*} [Field F] {n : ℕ} (c : F) (i j : Fin n)
    (h : (i : ℕ) ≠ (j : ℕ)) : Matrix.scalar (Fin n) c i j = 0 := by
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne]
  exact fun e => h (congrArg Fin.val e)

theorem isToeplitz_scalar {F : Type*} [Field F] {n : ℕ} (c : F) :
    IsToeplitz (Matrix.scalar (Fin n) c) := by
  intro i j k l h
  rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · have : k = l := by ext; have := congrArg Fin.val hij; omega
    simp [hij, this]
  · have : k ≠ l := fun hkl => hij (by ext; have := congrArg Fin.val hkl; omega)
    simp [hij, this]

theorem isUpper_scalar {F : Type*} [Field F] {n : ℕ} (c : F) :
    IsUpperTriangularToeplitz (Matrix.scalar (Fin n) c) :=
  ⟨isToeplitz_scalar c, fun i j h => scalar_apply_of_ne c i j (by omega)⟩

theorem isLower_scalar {F : Type*} [Field F] {n : ℕ} (c : F) :
    IsLowerTriangularToeplitz (Matrix.scalar (Fin n) c) :=
  ⟨isToeplitz_scalar c, fun i j h => scalar_apply_of_ne c i j (by omega)⟩

theorem isCirc_scalar {F : Type*} [Field F] {n : ℕ} (θ c : F) :
    IsThetaCirculant θ (Matrix.scalar (Fin n) c) := by
  refine ⟨isToeplitz_scalar c, fun i j k l h => ?_⟩
  have hi := i.isLt
  have hk := k.isLt
  rw [scalar_apply_of_ne c i j (by omega), scalar_apply_of_ne c k l (by omega), mul_zero]

/-! ### The classes in terms of the diagonal sequence -/

theorem upper_iff_coeff {F : Type*} [Field F] (n : ℕ) (c : ℤ → F) :
    IsUpperTriangularToeplitz (toeplitzMatrix n c) ↔
      ∀ d : ℤ, 1 ≤ d → d ≤ (n : ℤ) - 1 → c d = 0 := by
  constructor
  · rintro ⟨-, h⟩ d hd1 hd2
    lift d to ℕ using (by omega)
    have := h ⟨d, by omega⟩ ⟨0, by omega⟩ (by simp only; omega)
    simpa [toeplitzMatrix] using this
  · intro h
    refine ⟨ProductCriterion.isToeplitz_toeplitzMatrix n c, fun i j hij => ?_⟩
    simp only [toeplitzMatrix, Matrix.of_apply]
    have := i.isLt
    exact h _ (by omega) (by omega)

theorem lower_iff_coeff {F : Type*} [Field F] (n : ℕ) (c : ℤ → F) :
    IsLowerTriangularToeplitz (toeplitzMatrix n c) ↔
      ∀ d : ℤ, 1 ≤ d → d ≤ (n : ℤ) - 1 → c (d - n) = 0 := by
  constructor
  · rintro ⟨-, h⟩ d hd1 hd2
    lift d to ℕ using (by omega)
    have := h ⟨0, by omega⟩ ⟨n - d, by omega⟩ (by simp only; omega)
    simp only [toeplitzMatrix, Matrix.of_apply] at this
    rw [← this]
    congr 1
    push_cast
    omega
  · intro h
    refine ⟨ProductCriterion.isToeplitz_toeplitzMatrix n c, fun i j hij => ?_⟩
    simp only [toeplitzMatrix, Matrix.of_apply]
    have := j.isLt
    have e : (i : ℤ) - j = ((i : ℤ) - j + n) - n := by ring
    rw [e]
    exact h _ (by omega) (by omega)

theorem circ_iff_coeff {F : Type*} [Field F] (n : ℕ) (θ : F) (c : ℤ → F) :
    IsThetaCirculant θ (toeplitzMatrix n c) ↔
      ∀ d : ℤ, 1 ≤ d → d ≤ (n : ℤ) - 1 → c (d - n) = θ * c d := by
  constructor
  · rintro ⟨-, h⟩ d hd1 hd2
    lift d to ℕ using (by omega)
    have := h ⟨0, by omega⟩ ⟨n - d, by omega⟩ ⟨d, by omega⟩ ⟨0, by omega⟩
      (by simp only; omega)
    simp only [toeplitzMatrix, Matrix.of_apply, Nat.cast_zero, zero_sub, sub_zero] at this
    rw [show ((d : ℕ) : ℤ) - n = -((n - d : ℕ) : ℤ) by omega, this]
  · intro h
    refine ⟨ProductCriterion.isToeplitz_toeplitzMatrix n c, fun i j k l hijkl => ?_⟩
    simp only [toeplitzMatrix, Matrix.of_apply]
    have := j.isLt
    have := k.isLt
    have e : (i : ℤ) - j = ((k : ℤ) - l) - n := by omega
    rw [e]
    exact h _ (by omega) (by omega)

/-- Lemma 1 for `A = B = toeplitzMatrix n c`, with `j` replaced by `n - k`. -/
theorem sq_criterion {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) (c : ℤ → F) :
    IsToeplitz (toeplitzMatrix n c ^ 2) ↔
      ∀ i k : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 1 → 1 ≤ k → k ≤ (n : ℤ) - 1 →
        c i * c (k - n) = c (i - n) * c k := by
  rw [sq, toeplitz_mul_isToeplitz_iff n hn]
  constructor
  · intro h i k hi1 hi2 hk1 hk2
    have := h i (n - k) hi1 hi2 (by omega) (by omega)
    rwa [show -((n : ℤ) - k) = k - n by ring, show (n : ℤ) - (n - k) = k by ring] at this
  · intro h i j hi1 hi2 hj1 hj2
    have := h i (n - j) hi1 hi2 (by omega) (by omega)
    rwa [show (n : ℤ) - j - n = -j by ring] at this

end LineClassification

open LineClassification

/-- The report's convention `𝒞_0 := ℒ`. -/
theorem isThetaCirculant_zero_iff {F : Type*} [Field F] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) F) :
    IsThetaCirculant 0 T ↔ IsLowerTriangularToeplitz T := by
  constructor
  · intro hC
    refine ⟨hC.1, fun i j hij => ?_⟩
    rw [circ_above hC i j hij, zero_mul]
  · rintro ⟨hT, h⟩
    refine ⟨hT, fun i j k l hijkl => ?_⟩
    rw [zero_mul]
    have := k.isLt
    exact h i j (by omega)

/-- **Lemma 2(1).** For a field `F` and `n ≥ 2`, a Toeplitz `T` has Toeplitz
square iff `T ∈ 𝒰 ∪ ℒ ∪ ⋃_{θ ∈ F^×} 𝒞_θ`. -/
theorem isToeplitz_sq_iff {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T) :
    IsToeplitz (T ^ 2) ↔
      IsUpperTriangularToeplitz T ∨ IsLowerTriangularToeplitz T ∨
        ∃ θ : F, θ ≠ 0 ∧ IsThetaCirculant θ T := by
  obtain ⟨c, rfl⟩ := (isToeplitz_iff_exists_coeff_of_pos (by omega) T).1 hT
  rw [sq_criterion n (by omega), upper_iff_coeff, lower_iff_coeff]
  simp only [circ_iff_coeff]
  constructor
  · intro h
    by_cases ha : ∀ d : ℤ, 1 ≤ d → d ≤ (n : ℤ) - 1 → c d = 0
    · exact Or.inl ha
    push Not at ha
    obtain ⟨i₀, hi1, hi2, hne⟩ := ha
    have hb : ∀ d : ℤ, 1 ≤ d → d ≤ (n : ℤ) - 1 →
        c (d - n) = c (i₀ - n) / c i₀ * c d := by
      intro d hd1 hd2
      have := h i₀ d hi1 hi2 hd1 hd2
      rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, this]
    by_cases hθ : c (i₀ - n) / c i₀ = 0
    · refine Or.inr (Or.inl fun d hd1 hd2 => ?_)
      rw [hb d hd1 hd2, hθ, zero_mul]
    · exact Or.inr (Or.inr ⟨_, hθ, hb⟩)
  · rintro (h | h | ⟨θ, -, h⟩) i k hi1 hi2 hk1 hk2
    · rw [h i hi1 hi2, h k hk1 hk2, zero_mul, mul_zero]
    · rw [h i hi1 hi2, h k hk1 hk2, zero_mul, mul_zero]
    · rw [h i hi1 hi2, h k hk1 hk2]
      ring

/-- **Lemma 2(2), 𝒰 ∩ ℒ.** -/
theorem upper_and_lower_iff_scalar {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (T : Matrix (Fin n) (Fin n) F) :
    IsUpperTriangularToeplitz T ∧ IsLowerTriangularToeplitz T ↔
      ∃ c : F, T = Matrix.scalar (Fin n) c := by
  constructor
  · rintro ⟨hU, hL⟩
    exact eq_scalar_of_offDiag (by omega) T hU.1 (offDiag_of_lt T hU.2 hL.2)
  · rintro ⟨c, rfl⟩
    exact ⟨isUpper_scalar c, isLower_scalar c⟩

/-- **Lemma 2(2), 𝒰 ∩ 𝒞_θ** (`θ ≠ 0`). -/
theorem upper_and_circulant_iff_scalar {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (θ : F) (hθ : θ ≠ 0) (T : Matrix (Fin n) (Fin n) F) :
    IsUpperTriangularToeplitz T ∧ IsThetaCirculant θ T ↔
      ∃ c : F, T = Matrix.scalar (Fin n) c := by
  constructor
  · rintro ⟨hU, hC⟩
    refine eq_scalar_of_offDiag (by omega) T hU.1 (offDiag_of_lt T hU.2 fun i j hij => ?_)
    rw [circ_above hC i j hij, hU.2 _ _ (by simp only; omega), mul_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨isUpper_scalar c, isCirc_scalar θ c⟩

/-- **Lemma 2(2), ℒ ∩ 𝒞_θ** (`θ ≠ 0`). -/
theorem lower_and_circulant_iff_scalar {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (θ : F) (hθ : θ ≠ 0) (T : Matrix (Fin n) (Fin n) F) :
    IsLowerTriangularToeplitz T ∧ IsThetaCirculant θ T ↔
      ∃ c : F, T = Matrix.scalar (Fin n) c := by
  constructor
  · rintro ⟨hL, hC⟩
    refine eq_scalar_of_offDiag (by omega) T hL.1 (offDiag_of_lt T (fun i j hji => ?_) hL.2)
    have h := circ_below hC i j hji
    rw [hL.2 _ _ (by simp only; omega)] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hθ
  · rintro ⟨c, rfl⟩
    exact ⟨isLower_scalar c, isCirc_scalar θ c⟩

/-- **Lemma 2(2), 𝒞_θ ∩ 𝒞_θ'** (`θ, θ' ≠ 0`, `θ ≠ θ'`). -/
theorem circulant_and_circulant_iff_scalar {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (θ θ' : F) (hθ : θ ≠ 0) (hθ' : θ' ≠ 0) (hne : θ ≠ θ')
    (T : Matrix (Fin n) (Fin n) F) :
    IsThetaCirculant θ T ∧ IsThetaCirculant θ' T ↔
      ∃ c : F, T = Matrix.scalar (Fin n) c := by
  constructor
  · rintro ⟨hC, hC'⟩
    have hsub : θ - θ' ≠ 0 := sub_ne_zero.2 hne
    refine eq_scalar_of_offDiag (by omega) T hC.1 (offDiag_of_lt T (fun i j hji => ?_)
      (fun i j hij => ?_))
    · have h := (circ_below hC i j hji).symm.trans (circ_below hC' i j hji)
      have h' : (θ - θ') * T i j = 0 := by rw [sub_mul, h, sub_self]
      exact (mul_eq_zero.1 h').resolve_left hsub
    · have h := (circ_above hC i j hij).symm.trans (circ_above hC' i j hij)
      have h' : (θ - θ') * T ⟨(i : ℕ) + n - j, by omega⟩ ⟨0, by omega⟩ = 0 := by
        rw [sub_mul, h, sub_self]
      rw [circ_above hC i j hij, (mul_eq_zero.1 h').resolve_left hsub, mul_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨isCirc_scalar θ c, isCirc_scalar θ' c⟩

end ToeplitzInvolutionCounts
