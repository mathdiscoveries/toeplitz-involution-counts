/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.ProductCriterion
public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Size-`2` involutory MDS Toeplitz matrices in characteristic two (`prop:mds-two`)

A `2 × 2` matrix over a field is *MDS* when its four entries and its
determinant (its five square submatrices) are nonzero (`IsMDS2`). Tuncay,
Büyüksaraçoğlu Sakallı, Kurt Pehlivanoğlu, Yılmazgüç, Akleylek and Sakallı
(PeerJ Comput. Sci. 9 (2023) e1577, Remark 2 and Lemma 3) parametrize the
involutory MDS `2 × 2` Toeplitz matrices over
`𝔽_{2^m}` as `[[r, (r + 1) b], [(r + 1) b⁻¹, r]]` with `r ∉ {0, 1}` and
`b ≠ 0`. This module proves, over every field `F` of characteristic `2`:

1. a `2 × 2` matrix `T` is Toeplitz, involutory and MDS exactly when
   `t₀ ∉ {0, 1}`, `t₋₁ ≠ 0`, `T 1 1 = t₀` and `t₁ = (1 + t₀²) / t₋₁`
   (`mds2_involution_iff`), and exactly when `T` has the Tuncay et al. form
   (`mds2_involution_iff_tuncay`);
2. when `F` is finite with `q` elements there are exactly `(q - 2)(q - 1)`
   of them (`card_mds2_involution`);
3. if `ω² + ω + 1 = 0` then `[[ω, ω], [1, ω]]` is one of them
   (`omega_witness`); a field with `4` elements contains such an `ω`
   (`exists_omega_of_card_four`) and has `6` of these matrices
   (`card_mds2_involution_of_card_four`), and a field with `8` elements has
   `42` (`card_mds2_involution_of_card_eight`). Both fields have
   characteristic `2` because their order is even (`charP_two_of_card_even`).

Matrix coordinates: `T 0 0 = t₀`, `T 1 0 = t₁`, `T 0 1 = t₋₁`, matching
`T i j = t_{i-j}`. The bundled statement is
`ToeplitzInvolutionCounts.mds_two_breakdown`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace ToeplitzInvolutionCounts

/-- A `2 × 2` matrix is MDS when all four entries and its determinant are
nonzero, that is, when every square submatrix is nonsingular. -/
def IsMDS2 {F : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) : Prop :=
  (∀ i j : Fin 2, M i j ≠ 0) ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0

namespace MdsTwo

/-! ### `2 × 2` Toeplitz matrices as three diagonal values -/

section Shape

variable {R : Type*}

/-- The matrix `[[a, b], [c, a]]` is Toeplitz. -/
theorem isToeplitz_mat2 (a b c : R) : IsToeplitz !![a, b; c, a] := by
  rw [isToeplitz_iff_shift]
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hi hj; decide)

/-- A `2 × 2` matrix with equal diagonal entries is `[[t₀, t₋₁], [t₁, t₀]]`. -/
theorem eq_mat2_of {T : Matrix (Fin 2) (Fin 2) R} (h11 : T 1 1 = T 0 0) :
    T = !![T 0 0, T 0 1; T 1 0, T 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

/-- A `2 × 2` matrix is Toeplitz exactly when its diagonal entries agree. -/
theorem isToeplitz_two_iff {T : Matrix (Fin 2) (Fin 2) R} :
    IsToeplitz T ↔ T 1 1 = T 0 0 := by
  constructor
  · intro hT
    exact hT 1 1 0 0 (by decide)
  · intro h11
    rw [eq_mat2_of h11]
    exact isToeplitz_mat2 _ _ _

end Shape

section CommRing

variable {R : Type*} [CommRing R]

/-- The square of `[[a, b], [c, a]]`, entry by entry. -/
theorem mat2_sq (a b c : R) :
    (!![a, b; c, a]) ^ 2 = !![a ^ 2 + b * c, 2 * a * b; 2 * a * c, a ^ 2 + b * c] := by
  rw [sq, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- In characteristic `2`, `[[a, b], [c, a]]` squares to `I₂` exactly when
`a² + b c = 1`. -/
theorem mat2_sq_eq_one_iff [CharP R 2] (a b c : R) :
    (!![a, b; c, a]) ^ 2 = 1 ↔ a ^ 2 + b * c = 1 := by
  rw [mat2_sq, Matrix.one_fin_two]
  constructor
  · intro h
    simpa using congrFun (congrFun h 0) 0
  · intro h
    have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    simp only [h, h2, zero_mul]

/-- In characteristic `2`, a `2 × 2` Toeplitz `T` is an involution exactly when
`t₀² + t₋₁ t₁ = 1`. -/
theorem toeplitz2_sq_eq_one_iff [CharP R 2] {T : Matrix (Fin 2) (Fin 2) R}
    (hT : IsToeplitz T) : T ^ 2 = 1 ↔ T 0 0 ^ 2 + T 0 1 * T 1 0 = 1 := by
  have h := mat2_sq_eq_one_iff (T 0 0) (T 0 1) (T 1 0)
  rwa [← eq_mat2_of (isToeplitz_two_iff.1 hT)] at h

end CommRing

/-! ### Characteristic two: the characterization -/

section CharTwoField

variable {F : Type*} [Field F] [CharP F 2]

/-- **Item 1.** Over a field of characteristic `2`, a `2 × 2` matrix is
Toeplitz, involutory and MDS exactly when `t₀ ∉ {0, 1}`, `t₋₁ ≠ 0`, its
diagonal is constant and `t₁ = (1 + t₀²) / t₋₁`. -/
theorem mds2_involution_iff {T : Matrix (Fin 2) (Fin 2) F} :
    IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T ↔
      T 0 0 ≠ 0 ∧ T 0 0 ≠ 1 ∧ T 0 1 ≠ 0 ∧ T 1 1 = T 0 0 ∧
        T 1 0 = (1 + T 0 0 ^ 2) / T 0 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · rintro ⟨hT, hsq, hmds⟩
    unfold IsMDS2 at hmds
    obtain ⟨hne, -⟩ := hmds
    have h11 : T 1 1 = T 0 0 := isToeplitz_two_iff.1 hT
    have heq : T 0 0 ^ 2 + T 0 1 * T 1 0 = 1 := (toeplitz2_sq_eq_one_iff hT).1 hsq
    have h01 := hne 0 1
    have h10 := hne 1 0
    refine ⟨hne 0 0, ?_, h01, h11, ?_⟩
    · intro h
      rw [h] at heq
      have hbc : T 0 1 * T 1 0 = 0 := by linear_combination heq
      exact mul_ne_zero h01 h10 hbc
    · rw [eq_div_iff h01]
      linear_combination heq - T 0 0 ^ 2 * h2
  · rintro ⟨h00, h1, h01, h11, h10⟩
    have hT : IsToeplitz T := isToeplitz_two_iff.2 h11
    have hx : (1 + T 0 0 ^ 2) / T 0 1 * T 0 1 = 1 + T 0 0 ^ 2 := div_mul_cancel₀ _ h01
    have hbc : T 0 1 * T 1 0 = 1 + T 0 0 ^ 2 := by
      rw [h10]
      linear_combination hx
    have heq : T 0 0 ^ 2 + T 0 1 * T 1 0 = 1 := by
      linear_combination hbc + T 0 0 ^ 2 * h2
    have h1a : 1 + T 0 0 ^ 2 ≠ 0 := by
      intro h
      have hsq : (1 + T 0 0) * (1 + T 0 0) = 0 := by linear_combination h + T 0 0 * h2
      have h' : 1 + T 0 0 = 0 := by
        rcases mul_eq_zero.1 hsq with h' | h' <;> exact h'
      exact h1 (by linear_combination h' - h2)
    refine ⟨hT, (toeplitz2_sq_eq_one_iff hT).2 heq, ?_⟩
    unfold IsMDS2
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
      refine ⟨⟨h00, h01⟩, ?_, ?_⟩
      · rw [h10]
        exact div_ne_zero h1a h01
      · rw [h11]
        exact h00
    · have hdet : T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1 := by
        rw [h11]
        linear_combination heq - T 0 1 * T 1 0 * h2
      rw [hdet]
      exact one_ne_zero

/-- **Item 1, Tuncay et al. form.** Over a field of characteristic `2`, the
Toeplitz involutory MDS `2 × 2` matrices are exactly
`[[r, (r + 1) b], [(r + 1) b⁻¹, r]]` with `r ∉ {0, 1}` and `b ≠ 0`
(Tuncay et al. 2023, Lemma 3). -/
theorem mds2_involution_iff_tuncay {T : Matrix (Fin 2) (Fin 2) F} :
    IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T ↔
      ∃ r b : F, r ≠ 0 ∧ r ≠ 1 ∧ b ≠ 0 ∧
        T = !![r, (r + 1) * b; (r + 1) * b⁻¹, r] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hplus : ∀ r : F, r ≠ 1 → r + 1 ≠ 0 := by
    intro r hr h
    exact hr (by linear_combination h - h2)
  rw [mds2_involution_iff]
  constructor
  · rintro ⟨h00, h1, h01, h11, h10⟩
    have hs := hplus _ h1
    have hsinv : (T 0 0 + 1) * (T 0 0 + 1)⁻¹ = 1 := mul_inv_cancel₀ hs
    have e1 : T 0 1 = (T 0 0 + 1) * (T 0 1 / (T 0 0 + 1)) := by
      linear_combination -(T 0 1) * hsinv
    have e2 : T 1 0 = (T 0 0 + 1) * (T 0 1 / (T 0 0 + 1))⁻¹ := by
      rw [h10, inv_div]
      linear_combination -(T 0 0 * (T 0 1)⁻¹) * h2
    refine ⟨T 0 0, T 0 1 / (T 0 0 + 1), h00, h1, div_ne_zero h01 hs, ?_⟩
    calc T = !![T 0 0, T 0 1; T 1 0, T 0 0] := eq_mat2_of h11
      _ = _ := by rw [← e1, ← e2]
  · rintro ⟨r, b, hr0, hr1, hb, rfl⟩
    have hs := hplus _ hr1
    have hbinv : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
    refine ⟨hr0, hr1, ?_, rfl, ?_⟩
    · show (r + 1) * b ≠ 0
      exact mul_ne_zero hs hb
    · show (r + 1) * b⁻¹ = (1 + r ^ 2) / ((r + 1) * b)
      rw [eq_div_iff (mul_ne_zero hs hb)]
      linear_combination (r + 1) ^ 2 * hbinv + r * h2

/-- **Item 3, the witness.** In characteristic `2`, if `ω² + ω + 1 = 0`, then
`[[ω, ω], [1, ω]]` is Toeplitz, involutory and MDS. -/
theorem omega_witness {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    IsToeplitz !![ω, ω; (1 : F), ω] ∧ !![ω, ω; (1 : F), ω] ^ 2 = 1 ∧
      IsMDS2 !![ω, ω; (1 : F), ω] := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hω0 : ω ≠ 0 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hω : (1 : F) = 0)
  have hω1 : ω ≠ 1 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hω - h2 : (1 : F) = 0)
  refine mds2_involution_iff.2 ⟨hω0, hω1, hω0, rfl, ?_⟩
  show (1 : F) = (1 + ω ^ 2) / ω
  rw [eq_div_iff hω0]
  linear_combination -hω + ω * h2

variable [Fintype F]

open Classical in
/-- **Item 2.** Over a finite field with `q` elements and characteristic `2`,
there are exactly `(q - 2)(q - 1)` Toeplitz involutory MDS `2 × 2` matrices. -/
theorem card_mds2_involution :
    (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card =
      (Fintype.card F - 2) * (Fintype.card F - 1) := by
  have hA : (Finset.univ.filter fun a : F => a ≠ 0 ∧ a ≠ 1).card = Fintype.card F - 2 := by
    have hset : (Finset.univ.filter fun a : F => a ≠ 0 ∧ a ≠ 1) =
        Finset.univ \ {0, 1} := by
      ext a
      simp
    rw [hset, Finset.card_univ_sdiff, Finset.card_pair_eq_two_iff.2 zero_ne_one]
  have hB : (Finset.univ.filter fun b : F => b ≠ 0).card = Fintype.card F - 1 := by
    have hset : (Finset.univ.filter fun b : F => b ≠ 0) = Finset.univ \ {0} := by
      ext b
      simp
    rw [hset, Finset.card_univ_sdiff, Finset.card_singleton]
  let f : F × F → Matrix (Fin 2) (Fin 2) F :=
    fun x => !![x.1, x.2; (1 + x.1 ^ 2) / x.2, x.1]
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha : a = a' := by simpa [f] using congrFun (congrFun h 0) 0
    have hb : b = b' := by simpa [f] using congrFun (congrFun h 0) 1
    exact Prod.ext ha hb
  have himg : (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T) =
      ((Finset.univ.filter fun a : F => a ≠ 0 ∧ a ≠ 1) ×ˢ
        (Finset.univ.filter fun b : F => b ≠ 0)).image f := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    rw [mds2_involution_iff]
    constructor
    · rintro ⟨h00, h1, h01, h11, h10⟩
      refine ⟨T 0 0, T 0 1, ⟨⟨h00, h1⟩, h01⟩, ?_⟩
      show !![T 0 0, T 0 1; (1 + T 0 0 ^ 2) / T 0 1, T 0 0] = T
      rw [← h10]
      exact (eq_mat2_of h11).symm
    · rintro ⟨a, b, ⟨⟨ha, ha1⟩, hb⟩, rfl⟩
      exact ⟨ha, ha1, hb, rfl, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf, Finset.card_product, hA, hB]

end CharTwoField

/-! ### The fields with `4` and `8` elements -/

section SmallFields

variable {F : Type*} [Field F] [Fintype F]

/-- A finite field of even order has characteristic `2`. -/
theorem charP_two_of_card_even (h : Fintype.card F % 2 = 0) : CharP F 2 :=
  ringChar.of_eq (FiniteField.even_card_iff_char_two.2 h)

/-- A field with `4` elements contains a root of `ω² + ω + 1`. -/
theorem exists_omega_of_card_four (hq : Fintype.card F = 4) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  classical
  have hc : (Finset.univ \ ({0, 1} : Finset F)).card = 2 := by
    rw [Finset.card_univ_sdiff, hq, Finset.card_pair_eq_two_iff.2 zero_ne_one]
  obtain ⟨ω, hω⟩ : (Finset.univ \ ({0, 1} : Finset F)).Nonempty := by
    rw [← Finset.card_pos, hc]
    norm_num
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hω
  obtain ⟨h0, h1⟩ := hω
  have h3 : ω ^ 3 = 1 := by
    simpa [hq] using FiniteField.pow_card_sub_one_eq_one ω h0
  refine ⟨ω, ?_⟩
  have hprod : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 hprod with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

open Classical in
/-- **Item 3, `𝔽₄`.** A field with `4` elements has exactly `6` Toeplitz
involutory MDS `2 × 2` matrices. -/
theorem card_mds2_involution_of_card_four (hq : Fintype.card F = 4) :
    (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card = 6 := by
  have := charP_two_of_card_even (F := F) (by rw [hq])
  rw [card_mds2_involution, hq]

open Classical in
/-- **Item 3, `𝔽₈`.** A field with `8` elements has exactly `42` Toeplitz
involutory MDS `2 × 2` matrices. -/
theorem card_mds2_involution_of_card_eight (hq : Fintype.card F = 8) :
    (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card = 42 := by
  have := charP_two_of_card_even (F := F) (by rw [hq])
  rw [card_mds2_involution, hq]

end SmallFields

end MdsTwo

open MdsTwo in
open Classical in
/-- **Proposition `prop:mds-two`, bundled.** For a finite field `F`:
(1) in characteristic `2`, the Toeplitz involutory MDS `2 × 2` matrices are
characterized entrywise and by the Tuncay et al. parametrization, number
`(q - 2)(q - 1)`, and include `[[ω, ω], [1, ω]]` whenever `ω² + ω + 1 = 0`;
(2) if `|F| = 4` there are `6` of them and such an `ω` exists;
(3) if `|F| = 8` there are `42`. -/
theorem mds_two_breakdown {F : Type*} [Field F] [Fintype F] :
    (CharP F 2 →
      (∀ T : Matrix (Fin 2) (Fin 2) F,
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T ↔
          T 0 0 ≠ 0 ∧ T 0 0 ≠ 1 ∧ T 0 1 ≠ 0 ∧ T 1 1 = T 0 0 ∧
            T 1 0 = (1 + T 0 0 ^ 2) / T 0 1) ∧
      (∀ T : Matrix (Fin 2) (Fin 2) F,
        IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T ↔
          ∃ r b : F, r ≠ 0 ∧ r ≠ 1 ∧ b ≠ 0 ∧
            T = !![r, (r + 1) * b; (r + 1) * b⁻¹, r]) ∧
      (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
          IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card =
        (Fintype.card F - 2) * (Fintype.card F - 1) ∧
      ∀ ω : F, ω ^ 2 + ω + 1 = 0 →
        IsToeplitz !![ω, ω; (1 : F), ω] ∧ !![ω, ω; (1 : F), ω] ^ 2 = 1 ∧
          IsMDS2 !![ω, ω; (1 : F), ω]) ∧
    (Fintype.card F = 4 →
      (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
          IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card = 6 ∧
        ∃ ω : F, ω ^ 2 + ω + 1 = 0 ∧
          IsToeplitz !![ω, ω; (1 : F), ω] ∧ !![ω, ω; (1 : F), ω] ^ 2 = 1 ∧
            IsMDS2 !![ω, ω; (1 : F), ω]) ∧
    (Fintype.card F = 8 →
      (Finset.univ.filter fun T : Matrix (Fin 2) (Fin 2) F =>
          IsToeplitz T ∧ T ^ 2 = 1 ∧ IsMDS2 T).card = 42) := by
  refine ⟨?_, ?_, card_mds2_involution_of_card_eight⟩
  · intro hc
    exact ⟨fun _ => mds2_involution_iff, fun _ => mds2_involution_iff_tuncay,
      card_mds2_involution, fun _ hω => omega_witness hω⟩
  · intro hq
    have := charP_two_of_card_even (F := F) (by rw [hq])
    obtain ⟨ω, hω⟩ := exists_omega_of_card_four hq
    exact ⟨card_mds2_involution_of_card_four hq, ω, hω, omega_witness hω⟩

end ToeplitzInvolutionCounts
