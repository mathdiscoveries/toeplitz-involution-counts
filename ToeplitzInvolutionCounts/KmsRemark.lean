/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.SmallSizes
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The `n = 3` step of Kucerovsky, Mousavand and Sarraf (Proposition `prop:kms-n3`)

In the proof of their Theorem 3.1(iii) for `n = 3` and primes `p ≥ 5`
(Cogent Mathematics 3 (2016), p. 5), Kucerovsky, Mousavand and Sarraf write a
non-scalar involutory Toeplitz matrix `T = (t_{i-j})` over `𝔽_p` with
`t₀, t₁, t₋₁ ≠ 0`, solve the two corner equations for `t₂` and `t₋₂`, and
count the solutions of the single equation `t₀² + 2 t₁ t₋₁ = 1`, asserting
`2(p - 1)` of them. This module proves, over `ZMod p` for every prime `p ≥ 5`:

1. the equation `t₀² + 2 t₁ t₋₁ = 1` has exactly `(p - 3)(p - 1)` solutions
   with `t₀, t₁, t₋₁` all nonzero, equal to `2(p - 1)` at `p = 5` and larger
   for every `p ≥ 7` (`card_kms_triples`);
2. two explicit corner-completed triples over `ZMod 7` satisfy that equation
   and both corner equations, yet `(T ^ 2) 0 1 ≠ 0`, so `T ^ 2 ≠ 1`
   (`counterexamples_zmod_seven`);
3. under the corner equations and `t₀² + 2 t₁ t₋₁ = 1`, the full condition
   `T ^ 2 = 1` is equivalent to `9 t₀² = 1` and forces `t₁ t₋₁ = 4 t₀²`
   (`sq_eq_one_iff_of_corner`); a non-scalar Toeplitz `T` is an involution
   exactly when all these equations hold with `t₀, t₁, t₋₁ ≠ 0`
   (`sq_eq_one_iff_of_nonscalar`); `9 t₀² = 1` has exactly the two solutions
   `± 3⁻¹` (`nine_sq_eq_one`); and there are exactly `2(p - 1)` non-scalar
   involutory `3 × 3` Toeplitz matrices (`card_nonscalar_involution`).

Matrix coordinates: `T 0 0 = t₀`, `T 1 0 = t₁`, `T 0 1 = t₋₁`, `T 2 0 = t₂`,
`T 0 2 = t₋₂`, matching `T i j = t_{i-j}`. The bundled statement is
`ToeplitzInvolutionCounts.kms_n3_breakdown`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace ToeplitzInvolutionCounts

namespace KmsRemark

/-! ### `3 × 3` Toeplitz matrices as five diagonal values -/

section Shape

variable {R : Type*}

/-- The matrix `[[a, b, c], [d, a, b], [e, d, a]]` is Toeplitz. -/
theorem isToeplitz_mat3 (a b c d e : R) :
    IsToeplitz !![a, b, c; d, a, b; e, d, a] := by
  rw [isToeplitz_iff_shift]
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hi hj; decide)

/-- A `3 × 3` Toeplitz matrix is determined by `t₀, t₋₁, t₋₂, t₁, t₂`. -/
theorem eq_mat3 {T : Matrix (Fin 3) (Fin 3) R} (hT : IsToeplitz T) :
    T = !![T 0 0, T 0 1, T 0 2; T 1 0, T 0 0, T 0 1; T 2 0, T 1 0, T 0 0] := by
  have h11 : T 1 1 = T 0 0 := hT 1 1 0 0 (by decide)
  have h12 : T 1 2 = T 0 1 := hT 1 2 0 1 (by decide)
  have h21 : T 2 1 = T 1 0 := hT 2 1 1 0 (by decide)
  have h22 : T 2 2 = T 0 0 := hT 2 2 0 0 (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h12, h21, h22]

end Shape

section CommRing

variable {R : Type*} [CommRing R]

/-- The square of `[[a, b, c], [d, a, b], [e, d, a]]`, entry by entry. -/
theorem mat3_sq (a b c d e : R) :
    (!![a, b, c; d, a, b; e, d, a]) ^ 2 =
      !![a ^ 2 + b * d + c * e, 2 * a * b + c * d, b ^ 2 + 2 * a * c;
        2 * a * d + b * e, a ^ 2 + 2 * b * d, 2 * a * b + c * d;
        d ^ 2 + 2 * a * e, 2 * a * d + b * e, a ^ 2 + b * d + c * e] := by
  rw [sq, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `[[a, b, c], [d, a, b], [e, d, a]]` squares to `I₃` exactly when its six
distinct square entries take the identity values. -/
theorem mat3_sq_eq_one_iff (a b c d e : R) :
    (!![a, b, c; d, a, b; e, d, a]) ^ 2 = 1 ↔
      a ^ 2 + b * d + c * e = 1 ∧ 2 * a * b + c * d = 0 ∧ b ^ 2 + 2 * a * c = 0 ∧
        2 * a * d + b * e = 0 ∧ a ^ 2 + 2 * b * d = 1 ∧ d ^ 2 + 2 * a * e = 0 := by
  rw [mat3_sq]
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e02 := congrFun (congrFun h 0) 2
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    have e20 := congrFun (congrFun h 2) 0
    simp at e00 e01 e02 e10 e11 e20
    exact ⟨e00, e01, e02, e10, e11, e20⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [Matrix.one_fin_three, h1, h2, h3, h4, h5, h6]

/-- For a `3 × 3` Toeplitz `T`, `T ^ 2 = 1` as six equations in its diagonals. -/
theorem toeplitz3_sq_eq_one_iff {T : Matrix (Fin 3) (Fin 3) R} (hT : IsToeplitz T) :
    T ^ 2 = 1 ↔
      T 0 0 ^ 2 + T 0 1 * T 1 0 + T 0 2 * T 2 0 = 1 ∧
        2 * T 0 0 * T 0 1 + T 0 2 * T 1 0 = 0 ∧ T 0 1 ^ 2 + 2 * T 0 0 * T 0 2 = 0 ∧
        2 * T 0 0 * T 1 0 + T 0 1 * T 2 0 = 0 ∧ T 0 0 ^ 2 + 2 * T 0 1 * T 1 0 = 1 ∧
        T 1 0 ^ 2 + 2 * T 0 0 * T 2 0 = 0 := by
  have h := mat3_sq_eq_one_iff (T 0 0) (T 0 1) (T 0 2) (T 1 0) (T 2 0)
  rwa [← eq_mat3 hT] at h

/-- The scalar matrix `c I₃` as a literal. -/
theorem scalar_eq_mat3 (c : R) :
    Matrix.scalar (Fin 3) c = !![c, 0, 0; 0, c, 0; 0, 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CommRing

section Field

variable {F : Type*} [Field F]

/-- **Item 3, conditional form.** Let `T` be `3 × 3` Toeplitz with
`t₀, t₁, t₋₁ ≠ 0`, the corner equations `t₁² + 2 t₀ t₂ = 0` and
`t₋₁² + 2 t₀ t₋₂ = 0`, and `t₀² + 2 t₁ t₋₁ = 1`. If `2 ≠ 0`, then
`T ^ 2 = 1 ↔ 9 t₀² = 1`, and `T ^ 2 = 1` forces `t₁ t₋₁ = 4 t₀²`. -/
theorem sq_eq_one_iff_of_corner (h2 : (2 : F) ≠ 0) {T : Matrix (Fin 3) (Fin 3) F}
    (hT : IsToeplitz T) (h0 : T 0 0 ≠ 0) (_h1 : T 1 0 ≠ 0) (hm1 : T 0 1 ≠ 0)
    (hc1 : T 1 0 ^ 2 + 2 * T 0 0 * T 2 0 = 0) (hc2 : T 0 1 ^ 2 + 2 * T 0 0 * T 0 2 = 0)
    (hk : T 0 0 ^ 2 + 2 * T 1 0 * T 0 1 = 1) :
    (T ^ 2 = 1 ↔ 9 * T 0 0 ^ 2 = 1) ∧ (T ^ 2 = 1 → T 1 0 * T 0 1 = 4 * T 0 0 ^ 2) := by
  rw [toeplitz3_sq_eq_one_iff hT]
  set a := T 0 0
  set b := T 0 1
  set c := T 0 2
  set d := T 1 0
  set e := T 2 0
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 h0
  -- `E01` with the second corner equation gives `b (4 a² - d b) = 0`.
  have key : ∀ _ : 2 * a * b + c * d = 0, d * b = 4 * a ^ 2 := by
    intro E01
    have hprod : b * (4 * a ^ 2 - d * b) = 0 := by
      linear_combination 2 * a * E01 - d * hc2
    rcases mul_eq_zero.1 hprod with hb | hb
    · exact absurd hb hm1
    · linear_combination -hb
  refine ⟨⟨fun ⟨_, E01, _, _, _, _⟩ => ?_, fun h9 => ?_⟩,
    fun ⟨_, E01, _, _, _, _⟩ => key E01⟩
  · linear_combination hk - 2 * key E01
  · have hdb2 : 2 * (d * b - 4 * a ^ 2) = 0 := by linear_combination hk - h9
    have hdb : d * b = 4 * a ^ 2 := by
      rcases mul_eq_zero.1 hdb2 with h | h
      · exact absurd h h2
      · linear_combination h
    have E01 : 2 * a * b + c * d = 0 := by
      have : (2 * a) * (2 * a * b + c * d) = 0 := by
        linear_combination d * hc2 - b * hdb
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2a
      · exact h
    have E10 : 2 * a * d + b * e = 0 := by
      have : (2 * a) * (2 * a * d + b * e) = 0 := by
        linear_combination b * hc1 - d * hdb
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2a
      · exact h
    have E00 : a ^ 2 + b * d + c * e = 1 := by
      have h4a : (4 * a ^ 2) ≠ 0 := by
        have : (4 : F) * a ^ 2 = (2 * a) * (2 * a) := by ring
        rw [this]
        exact mul_ne_zero h2a h2a
      have : (4 * a ^ 2) * (a ^ 2 + b * d + c * e - 1) = 0 := by
        linear_combination (2 * a * e) * hc2 - b ^ 2 * hc1 + (b * d + 8 * a ^ 2) * hdb +
          4 * a ^ 2 * h9
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h4a
      · linear_combination h
    exact ⟨E00, E01, hc2, E10, by linear_combination hk, hc1⟩

/-- A non-scalar `3 × 3` Toeplitz involution has `t₀, t₁, t₋₁ ≠ 0`
(whenever `2 ≠ 0`). -/
theorem nonzero_of_nonscalar (h2 : (2 : F) ≠ 0) {T : Matrix (Fin 3) (Fin 3) F}
    (hT : IsToeplitz T) (hsq : T ^ 2 = 1)
    (hns : ∀ c : F, T ≠ Matrix.scalar (Fin 3) c) :
    T 0 0 ≠ 0 ∧ T 1 0 ≠ 0 ∧ T 0 1 ≠ 0 := by
  obtain ⟨_, E01, E02, E10, E11, E20⟩ := (toeplitz3_sq_eq_one_iff hT).1 hsq
  have hscalar : T 0 1 = 0 → T 0 2 = 0 → T 1 0 = 0 → T 2 0 = 0 → False := by
    intro hb hc hd he
    have hT3 := eq_mat3 hT
    rw [hb, hc, hd, he, ← scalar_eq_mat3] at hT3
    exact hns _ hT3
  have ha : T 0 0 ≠ 0 := by
    intro ha
    rw [ha] at E02 E20 E11
    have hb : T 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination E02)
    have hd : T 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination E20)
    rw [hb, hd] at E11
    have h10 : (1 : F) = 0 := by linear_combination -E11
    exact one_ne_zero h10
  have h2a : 2 * T 0 0 ≠ 0 := mul_ne_zero h2 ha
  refine ⟨ha, fun hd => ?_, fun hb => ?_⟩
  · rw [hd] at E20 E01
    have he : T 2 0 = 0 := by
      have : (2 * T 0 0) * T 2 0 = 0 := by linear_combination E20
      exact (mul_eq_zero.1 this).resolve_left h2a
    have hb : T 0 1 = 0 := by
      have : (2 * T 0 0) * T 0 1 = 0 := by linear_combination E01
      exact (mul_eq_zero.1 this).resolve_left h2a
    have hc : T 0 2 = 0 := by
      rw [hb] at E02
      have : (2 * T 0 0) * T 0 2 = 0 := by linear_combination E02
      exact (mul_eq_zero.1 this).resolve_left h2a
    exact hscalar hb hc hd he
  · rw [hb] at E02 E10
    have hc : T 0 2 = 0 := by
      have : (2 * T 0 0) * T 0 2 = 0 := by linear_combination E02
      exact (mul_eq_zero.1 this).resolve_left h2a
    have hd : T 1 0 = 0 := by
      have : (2 * T 0 0) * T 1 0 = 0 := by linear_combination E10
      exact (mul_eq_zero.1 this).resolve_left h2a
    have he : T 2 0 = 0 := by
      rw [hd] at E20
      have : (2 * T 0 0) * T 2 0 = 0 := by linear_combination E20
      exact (mul_eq_zero.1 this).resolve_left h2a
    exact hscalar hb hc hd he

/-- **Item 3, unconditional form.** If `2 ≠ 0`, a non-scalar `3 × 3` Toeplitz
`T` satisfies `T ^ 2 = 1` exactly when `t₀, t₁, t₋₁ ≠ 0`, both corner
equations hold, `t₀² + 2 t₁ t₋₁ = 1`, and `9 t₀² = 1`. -/
theorem sq_eq_one_iff_of_nonscalar (h2 : (2 : F) ≠ 0) {T : Matrix (Fin 3) (Fin 3) F}
    (hT : IsToeplitz T) (hns : ∀ c : F, T ≠ Matrix.scalar (Fin 3) c) :
    T ^ 2 = 1 ↔
      T 0 0 ≠ 0 ∧ T 1 0 ≠ 0 ∧ T 0 1 ≠ 0 ∧ T 1 0 ^ 2 + 2 * T 0 0 * T 2 0 = 0 ∧
        T 0 1 ^ 2 + 2 * T 0 0 * T 0 2 = 0 ∧ T 0 0 ^ 2 + 2 * T 1 0 * T 0 1 = 1 ∧
        9 * T 0 0 ^ 2 = 1 := by
  constructor
  · intro hsq
    obtain ⟨h0, h1, hm1⟩ := nonzero_of_nonscalar h2 hT hsq hns
    obtain ⟨_, _, E02, _, E11, E20⟩ := (toeplitz3_sq_eq_one_iff hT).1 hsq
    have hk : T 0 0 ^ 2 + 2 * T 1 0 * T 0 1 = 1 := by linear_combination E11
    exact ⟨h0, h1, hm1, E20, E02, hk,
      ((sq_eq_one_iff_of_corner h2 hT h0 h1 hm1 E20 E02 hk).1.1 hsq)⟩
  · rintro ⟨h0, h1, hm1, hc1, hc2, hk, h9⟩
    exact (sq_eq_one_iff_of_corner h2 hT h0 h1 hm1 hc1 hc2 hk).1.2 h9

end Field

/-! ### Prime fields `ZMod p`, `p ≥ 5` -/

section ZModP

variable {p : ℕ} [Fact p.Prime]

theorem natCast_ne_zero_of_lt {n : ℕ} (hn0 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hn0 h) (by omega)

theorem two_ne_zero_of_five_le (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h := natCast_ne_zero_of_lt (p := p) (n := 2) (by norm_num) (by omega)
  exact_mod_cast h

theorem three_ne_zero_of_five_le (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have h := natCast_ne_zero_of_lt (p := p) (n := 3) (by norm_num) (by omega)
  exact_mod_cast h

/-- **Item 1.** For a prime `p ≥ 5`, exactly `(p - 3)(p - 1)` triples
`(t₀, t₁, t₋₁)` of nonzero elements of `𝔽_p` solve `t₀² + 2 t₁ t₋₁ = 1`. -/
theorem card_kms_triples (hp : 5 ≤ p) :
    (Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 ^ 2 + 2 * t.2.1 * t.2.2 = 1).card =
      (p - 3) * (p - 1) := by
  have h2 := two_ne_zero_of_five_le hp
  have hA : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1).card = p - 3 := by
    have hset : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) =
        Finset.univ \ {0, 1, -1} := by
      ext a
      simp
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have h0m : (0 : ZMod p) ≠ -1 := (neg_ne_zero.2 one_ne_zero).symm
    have h1m : (1 : ZMod p) ≠ -1 := by
      intro h
      exact h2 (by linear_combination h)
    rw [hset, Finset.card_univ_sdiff, ZMod.card,
      Finset.card_eq_three.2 ⟨0, 1, -1, h01, h0m, h1m, rfl⟩]
  have hB : (Finset.univ.filter fun d : ZMod p => d ≠ 0).card = p - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  let f : ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun x => (x.1, x.2, (1 - x.1 ^ 2) / (2 * x.2))
  have hf : Function.Injective f := by
    rintro ⟨a, d⟩ ⟨a', d'⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have himg : (Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 ^ 2 + 2 * t.2.1 * t.2.2 = 1) =
      ((Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) ×ˢ
        (Finset.univ.filter fun d : ZMod p => d ≠ 0)).image f := by
    ext ⟨a, d, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, f, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hd, hb, heq⟩
      refine ⟨a, d, ⟨⟨ha, ?_, ?_⟩, hd⟩, rfl, rfl, ?_⟩
      · rintro rfl
        have : (2 * d) * b = 0 := by linear_combination heq
        rcases mul_eq_zero.1 this with h | h
        · exact mul_ne_zero h2 hd h
        · exact hb h
      · rintro rfl
        have : (2 * d) * b = 0 := by linear_combination heq
        rcases mul_eq_zero.1 this with h | h
        · exact mul_ne_zero h2 hd h
        · exact hb h
      · rw [div_eq_iff (mul_ne_zero h2 hd)]
        linear_combination -heq
    · rintro ⟨a', d', ⟨⟨ha, ha1, ham1⟩, hd⟩, haa, hdd, hbb⟩
      rw [← haa, ← hdd, ← hbb]
      have h1a : 1 - a' ^ 2 ≠ 0 := by
        intro h
        have : (1 - a') * (1 + a') = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · exact ha1 (by linear_combination -h)
        · exact ham1 (by linear_combination h)
      refine ⟨ha, hd, div_ne_zero h1a (mul_ne_zero h2 hd), ?_⟩
      have hx : (1 - a' ^ 2) / (2 * d') * (2 * d') = 1 - a' ^ 2 :=
        div_mul_cancel₀ _ (mul_ne_zero h2 hd)
      linear_combination hx
  rw [himg, Finset.card_image_of_injective _ hf, Finset.card_product, hA, hB]

/-- **Item 3, the two values of `t₀`.** For a prime `p ≥ 5`, the solutions of
`9 t₀² = 1` in `𝔽_p` are exactly `3⁻¹` and `-3⁻¹`, and these are distinct. -/
theorem nine_sq_eq_one (hp : 5 ≤ p) :
    (Finset.univ.filter fun t : ZMod p => 9 * t ^ 2 = 1) = {3⁻¹, -3⁻¹} ∧
      (3⁻¹ : ZMod p) ≠ -3⁻¹ := by
  have h2 := two_ne_zero_of_five_le hp
  have h3 := three_ne_zero_of_five_le hp
  refine ⟨?_, ?_⟩
  · ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have : (3 * t - 1) * (3 * t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · left
        exact eq_inv_of_mul_eq_one_left (by linear_combination h' : t * 3 = 1)
      · right
        have hneg : -t = 3⁻¹ :=
          eq_inv_of_mul_eq_one_left (by linear_combination -h' : -t * 3 = 1)
        linear_combination -hneg
    · have h3i : (3 : ZMod p) * 3⁻¹ = 1 := mul_inv_cancel₀ h3
      rintro (rfl | rfl)
      · linear_combination (3 * 3⁻¹ + 1) * h3i
      · linear_combination (3 * 3⁻¹ + 1) * h3i
  · intro h
    have : (2 : ZMod p) * 3⁻¹ = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h2 h'
    · exact inv_ne_zero h3 h'

open Classical in
/-- **Item 3, the count.** For a prime `p ≥ 5`, there are exactly `2(p - 1)`
non-scalar involutory `3 × 3` Toeplitz matrices over `𝔽_p`. -/
theorem card_nonscalar_involution (hp : 5 ≤ p) :
    (Finset.univ.filter fun T : Matrix (Fin 3) (Fin 3) (ZMod p) =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c).card =
      2 * (p - 1) := by
  have h2 := two_ne_zero_of_five_le hp
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have htot : involutionCount (ZMod p) 3 = 2 * p :=
    (involutionCount_three_size (ZMod p) p (ZMod.card p) hodd).1
      (by rw [ZMod.ringChar_zmod_n]; omega)
  set S := Finset.univ.filter fun T : Matrix (Fin 3) (Fin 3) (ZMod p) =>
    IsToeplitz T ∧ T ^ 2 = 1 with hS
  have hScard : S.card = 2 * p := by
    rw [← htot, hS, involutionCount]
    congr 1
    ext T
    simp
  have hne : Matrix.scalar (Fin 3) (1 : ZMod p) ≠ Matrix.scalar (Fin 3) (-1) := by
    rw [Ne, Matrix.scalar_inj]
    intro h
    exact h2 (by linear_combination h)
  have hsc : (S.filter fun T => ¬ ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c) =
      {Matrix.scalar (Fin 3) 1, Matrix.scalar (Fin 3) (-1)} := by
    ext T
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_forall, ne_eq, not_not]
    constructor
    · rintro ⟨⟨_, hsq⟩, c, rfl⟩
      rw [← map_pow,
        ← map_one (Matrix.scalar (Fin 3) : ZMod p →+* Matrix (Fin 3) (Fin 3) (ZMod p)),
        Matrix.scalar_inj, sq_eq_one_iff] at hsq
      rcases hsq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨?_, ?_⟩, 1, rfl⟩
        · rw [scalar_eq_mat3]; exact isToeplitz_mat3 _ _ _ _ _
        · rw [← map_pow, one_pow, map_one]
      · refine ⟨⟨?_, ?_⟩, -1, rfl⟩
        · rw [scalar_eq_mat3]; exact isToeplitz_mat3 _ _ _ _ _
        · rw [← map_pow, neg_one_sq, map_one]
  have hfilt : (S.filter fun T => ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c) =
      Finset.univ.filter fun T : Matrix (Fin 3) (Fin 3) (ZMod p) =>
        IsToeplitz T ∧ T ^ 2 = 1 ∧ ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c := by
    ext T
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hsplit : (S.filter fun T => ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c).card +
      (S.filter fun T => ¬ ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  rw [hsc, Finset.card_pair_eq_two_iff.2 hne, hScard, hfilt] at hsplit
  omega

end ZModP

/-! ### The explicit counterexamples over `𝔽_7` -/

/-- **Item 2.** Over `ZMod 7`, the corner-completed Toeplitz matrices with
`(t₀, t₁, t₋₁, t₂, t₋₂) = (3, 1, 3, 1, 2)` and `(3, 3, 1, 2, 1)` satisfy
`t₀² + 2 t₁ t₋₁ = 1` and both corner equations `(T²)₀₂ = (T²)₂₀ = 0`, yet
`(T²)₀₁ = 6` and `2` respectively, so neither squares to `I₃`. -/
theorem counterexamples_zmod_seven :
    (IsToeplitz !![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ∧
      (3 : ZMod 7) ^ 2 + 2 * 1 * 3 = 1 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 0 2 = 0 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 2 0 = 0 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 0 1 = 6 ∧
      !![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2 ≠ 1) ∧
    (IsToeplitz !![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ∧
      (3 : ZMod 7) ^ 2 + 2 * 3 * 1 = 1 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 0 2 = 0 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 2 0 = 0 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 0 1 = 2 ∧
      !![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2 ≠ 1) := by
  refine ⟨⟨isToeplitz_mat3 _ _ _ _ _, by decide, ?_, ?_, ?_, ?_⟩,
    ⟨isToeplitz_mat3 _ _ _ _ _, by decide, ?_, ?_, ?_, ?_⟩⟩
  all_goals rw [mat3_sq]
  all_goals first
    | (intro h
       have h01 := congrFun (congrFun h 0) 1
       revert h01
       decide)
    | decide

end KmsRemark

open KmsRemark in
open Classical in
/-- **Proposition `prop:kms-n3` (the KMS `n = 3` algebraic step).**
Write a `3 × 3` Toeplitz matrix as `T = (t_{i-j})`, so `T 0 0 = t₀`,
`T 1 0 = t₁`, `T 0 1 = t₋₁`, `T 2 0 = t₂`, `T 0 2 = t₋₂`. For every prime
`p ≥ 5`:

1. exactly `(p - 3)(p - 1)` triples of nonzero `(t₀, t₁, t₋₁)` solve
   `t₀² + 2 t₁ t₋₁ = 1`; this is `2(p - 1)` at `p = 5` and exceeds `2(p - 1)`
   for `p ≥ 7`;
2. over `𝔽_7`, the corner-completed triples `(3, 1, 3) ↦ (t₂, t₋₂) = (1, 2)`
   and `(3, 3, 1) ↦ (2, 1)` satisfy that equation and both corner equations,
   yet `(T²)₀₁ ≠ 0`, so `T² ≠ I₃`;
3. under the corner equations and `t₀² + 2 t₁ t₋₁ = 1` (with
   `t₀, t₁, t₋₁ ≠ 0`), `T² = I₃ ↔ 9 t₀² = 1`, and `T² = I₃` forces
   `t₁ t₋₁ = 4 t₀²`; a non-scalar Toeplitz `T` satisfies `T² = I₃` exactly when
   `t₀, t₁, t₋₁ ≠ 0`, both corner equations, `t₀² + 2 t₁ t₋₁ = 1` and
   `9 t₀² = 1` hold; `9 t₀² = 1` has exactly the two solutions `± 3⁻¹`; and
   there are exactly `2(p - 1)` non-scalar involutory `3 × 3` Toeplitz matrices
   over `𝔽_p`, out of `2p` in total. -/
theorem kms_n3_breakdown :
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
          t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 ^ 2 + 2 * t.2.1 * t.2.2 = 1).card =
        (p - 3) * (p - 1) ∧
      (p = 5 → (p - 3) * (p - 1) = 2 * (p - 1)) ∧
      (7 ≤ p → 2 * (p - 1) < (p - 3) * (p - 1))) ∧
    ((IsToeplitz !![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ∧
      (3 : ZMod 7) ^ 2 + 2 * 1 * 3 = 1 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 0 2 = 0 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 2 0 = 0 ∧
      (!![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2) 0 1 = 6 ∧
      !![(3 : ZMod 7), 3, 2; 1, 3, 3; 1, 1, 3] ^ 2 ≠ 1) ∧
    (IsToeplitz !![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ∧
      (3 : ZMod 7) ^ 2 + 2 * 3 * 1 = 1 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 0 2 = 0 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 2 0 = 0 ∧
      (!![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2) 0 1 = 2 ∧
      !![(3 : ZMod 7), 1, 1; 3, 3, 1; 2, 3, 3] ^ 2 ≠ 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ T : Matrix (Fin 3) (Fin 3) (ZMod p), IsToeplitz T →
        T 0 0 ≠ 0 → T 1 0 ≠ 0 → T 0 1 ≠ 0 →
        T 1 0 ^ 2 + 2 * T 0 0 * T 2 0 = 0 → T 0 1 ^ 2 + 2 * T 0 0 * T 0 2 = 0 →
        T 0 0 ^ 2 + 2 * T 1 0 * T 0 1 = 1 →
        (T ^ 2 = 1 ↔ 9 * T 0 0 ^ 2 = 1) ∧ (T ^ 2 = 1 → T 1 0 * T 0 1 = 4 * T 0 0 ^ 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ T : Matrix (Fin 3) (Fin 3) (ZMod p), IsToeplitz T →
        (∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c) →
        (T ^ 2 = 1 ↔
          T 0 0 ≠ 0 ∧ T 1 0 ≠ 0 ∧ T 0 1 ≠ 0 ∧ T 1 0 ^ 2 + 2 * T 0 0 * T 2 0 = 0 ∧
            T 0 1 ^ 2 + 2 * T 0 0 * T 0 2 = 0 ∧ T 0 0 ^ 2 + 2 * T 1 0 * T 0 1 = 1 ∧
            9 * T 0 0 ^ 2 = 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (Finset.univ.filter fun t : ZMod p => 9 * t ^ 2 = 1) = {3⁻¹, -3⁻¹} ∧
        (3⁻¹ : ZMod p) ≠ -3⁻¹) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (Finset.univ.filter fun T : Matrix (Fin 3) (Fin 3) (ZMod p) =>
          IsToeplitz T ∧ T ^ 2 = 1 ∧ ∀ c : ZMod p, T ≠ Matrix.scalar (Fin 3) c).card =
        2 * (p - 1) ∧
      involutionCount (ZMod p) 3 = 2 * p) := by
  refine ⟨fun p _ hp => ⟨card_kms_triples hp, fun h => by subst h; norm_num,
      fun h => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩,
    counterexamples_zmod_seven,
    fun p _ hp T hT h0 h1 hm1 hc1 hc2 hk =>
      sq_eq_one_iff_of_corner (two_ne_zero_of_five_le hp) hT h0 h1 hm1 hc1 hc2 hk,
    fun p _ hp T hT hns => sq_eq_one_iff_of_nonscalar (two_ne_zero_of_five_le hp) hT hns,
    fun p _ hp => nine_sq_eq_one hp,
    fun p _ hp => ⟨card_nonscalar_involution hp, ?_⟩⟩
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  exact (involutionCount_three_size (ZMod p) p (ZMod.card p) hodd).1
    (by rw [ZMod.ringChar_zmod_n]; omega)

end ToeplitzInvolutionCounts
