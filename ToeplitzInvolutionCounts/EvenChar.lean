/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.CountTools
public import ToeplitzInvolutionCounts.EvenPoly

/-!
# Theorem 1(b), 1(c), Corollary 1 and the even-`q` restrictions of Theorem 2

Even `q` (characteristic 2): one scalar involution, `N_0 = q ^ ⌊n/2⌋`, and
`N_θ = q ^ (n/2)` or `1`; the master decomposition gives
`φ(2t, q) = (q + 1) q ^ t - q` and `φ(2t + 1, q) = 2 q ^ t - 1`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

namespace EvenChar

open CountTools

open Classical in
theorem involutionCount_eq_card (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    involutionCount F n = (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ T ^ 2 = (0 : F) • T + (1 : F) • (1 : Matrix (Fin n) (Fin n) F)).card := by
  unfold involutionCount
  congr 1
  ext T
  simp

open Classical in
theorem filter_quadratic_eq (F : Type*) [Field F] [Fintype F] (n : ℕ) (a b : F) :
    (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ T ^ 2 = a • T + b • (1 : Matrix (Fin n) (Fin n) F)) =
      Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ aeval T (X ^ 2 - C a * X - C b) = 0 := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aeval_quadratic_eq_zero_iff]

open Classical in
/-- In characteristic 2, `1` is the only square root of `1`. -/
theorem card_invol_scalar (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0) :
    (Finset.univ.filter fun c : F => c ^ 2 = 0 * c + 1).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zero_mul,
    zero_add]
  constructor
  · intro h
    have : (c - 1) ^ 2 = 0 := by
      have e : (c - 1) ^ 2 = c ^ 2 - 1 - 2 * (c - 1) := by ring
      rw [e, h, h2]; ring
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
  · rintro rfl; simp

open Classical in
theorem card_invol_scalar_alt (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0) :
    (Finset.univ.filter fun c : F =>
      (X ^ 2 - C 0 * X - C 1 : F[X]).eval c = 0).card = 1 := by
  refine Eq.trans ?_ (card_invol_scalar F h2)
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_quadratic_eq_zero_iff]

open Classical in
/-- Master decomposition for involutions in characteristic 2, `n ≥ 2`, with constant
`N_θ` (`θ ≠ 0`). -/
theorem involutionCount_char_two (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0)
    (n : ℕ) (hn : 2 ≤ n) (N₀ N : ℕ)
    (h0 : polySolCount F n (X ^ n) (X ^ 2 - C 0 * X - C 1) = N₀)
    (hθ : ∀ θ : F, θ ≠ 0 → polySolCount F n (X ^ n - C θ) (X ^ 2 - C 0 * X - C 1) = N) :
    (involutionCount F n : ℤ) =
      1 + 2 * ((N₀ : ℤ) - 1) + ((Fintype.card F : ℤ) - 1) * ((N : ℤ) - 1) := by
  rw [involutionCount_eq_card, filter_quadratic_eq,
    card_toeplitz_aeval_quadratic F n hn 0 1 _ rfl, card_invol_scalar_alt F h2, h0]
  rw [Finset.sum_congr rfl (fun θ hθ' => by
    rw [hθ θ (Finset.mem_filter.1 hθ').2])]
  rw [Finset.sum_const, card_ne_zero_eq, nsmul_eq_mul]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [hq]
  ring

open Classical in
theorem involutionCount_one_char_two (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0) :
    involutionCount F 1 = 1 := by
  rw [involutionCount_eq_card, card_fin_one, card_invol_scalar F h2]

end EvenChar

open EvenChar CountTools

/-- **Theorem 1(b), even `q`, even `n`.** For `n = 2t ≥ 1`,
`φ(n, q) = 2 q ^ t - 1 + (q - 1)(q ^ t - 1) = (q + 1) q ^ t - q`. -/
theorem involutionCount_of_even_of_even (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (hn : 1 ≤ n)
    (ht : n = 2 * t) :
    (involutionCount F n : ℤ) =
        2 * (q : ℤ) ^ t - 1 + ((q : ℤ) - 1) * ((q : ℤ) ^ t - 1) ∧
      (involutionCount F n : ℤ) = ((q : ℤ) + 1) * (q : ℤ) ^ t - (q : ℤ) := by
  have h2 := two_eq_zero_of_even F q hcard hq
  obtain ⟨t1, rfl⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
  subst ht
  have key := involutionCount_char_two F h2 (2 * (t1 + 1)) (by omega) (q ^ (t1 + 1))
    (q ^ (t1 + 1))
    (hcard ▸ polySolCount_involution_X_pow_of_two_eq_zero F h2 _ (t1 + 1) (Or.inl rfl))
    (fun θ hθ => hcard ▸ polySolCount_involution_even_of_two_eq_zero F h2 θ hθ (t1 + 1)
      (by omega))
  rw [hcard] at key
  push_cast at key
  constructor <;> rw [key] <;> ring

/-- **Theorem 1(c), even `q`, odd `n`.** For `n = 2t + 1`,
`φ(n, q) = 2 q ^ t - 1`. -/
theorem involutionCount_of_even_of_odd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Even q) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 * (q : ℤ) ^ t - 1 := by
  have h2 := two_eq_zero_of_even F q hcard hq
  subst ht
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [involutionCount_one_char_two F h2]; norm_num
  · have key := involutionCount_char_two F h2 (2 * t + 1) (by omega) (q ^ t) 1
      (hcard ▸ polySolCount_involution_X_pow_of_two_eq_zero F h2 _ t (Or.inr rfl))
      (fun θ hθ => polySolCount_involution_odd_of_two_eq_zero F h2 θ hθ t)
    rw [key, hcard]
    push_cast
    ring

/-- **Corollary 1, even `n`.** For `q = 2` and every even `n = 2t ≥ 2`,
`φ(n, 2) = 3 · 2 ^ t - 2`. -/
theorem involutionCount_two_of_even (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t) (ht1 : 1 ≤ t) :
    (involutionCount F n : ℤ) = 3 * 2 ^ t - 2 := by
  have := (involutionCount_of_even_of_even F 2 hcard even_two n t (by omega) ht).2
  rw [this]
  norm_num

/-- **Corollary 1, recurrence.** For `q = 2`: `φ(2, 2) = 4` and
`φ(n, 2) = 2 φ(n - 2, 2) + 2` for every even `n = 2(t + 1) ≥ 4`. -/
theorem involutionCount_two_recurrence (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) :
    involutionCount F 2 = 4 ∧
      ∀ t : ℕ, 1 ≤ t → involutionCount F (2 * (t + 1)) = 2 * involutionCount F (2 * t) + 2 := by
  have h := fun t (ht1 : 1 ≤ t) => involutionCount_two_of_even F hcard (2 * t) t rfl ht1
  refine ⟨?_, fun t ht1 => ?_⟩
  · have := h 1 le_rfl
    norm_num at this
    exact_mod_cast this
  · have e1 := h (t + 1) (by omega)
    have e2 := h t ht1
    have : (involutionCount F (2 * (t + 1)) : ℤ) = 2 * involutionCount F (2 * t) + 2 := by
      rw [e1, e2, pow_succ]; ring
    exact_mod_cast this

/-- **Corollary 1, odd `n`.** For `q = 2` and every odd `n = 2t + 1 ≥ 1`,
`φ(n, 2) = 2 ^ (t + 1) - 1` (that is, `2 ^ ((n + 1) / 2) - 1`). -/
theorem involutionCount_two_of_odd (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (n t : ℕ) (ht : n = 2 * t + 1) :
    (involutionCount F n : ℤ) = 2 ^ (t + 1) - 1 := by
  rw [involutionCount_of_even_of_odd F 2 hcard even_two n t ht, pow_succ]
  push_cast
  ring

/-- **Theorem 2, domain restriction at `(ℓ, q) = (3, 2)`.** `φ(3, 2) = 3`,
while the formula of (c) (with `o = ord_3(2) = 2`, `s = 1`) evaluates to `4`. -/
theorem involutionCount_three_of_card_two (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) :
    involutionCount F 3 = 3 ∧
      (involutionCount F 3 : ℤ) ≠ 2 + ((2 : ℤ) - 1) * (2 ^ (1 + 1) - 2) := by
  have h := involutionCount_of_even_of_odd F 2 hcard even_two 3 1 rfl
  norm_num at h
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [h]
  norm_num

/-- **Theorem 2, domain restriction at `(ℓ, q) = (3, 4)`.** `φ(3, 4) = 7`,
while the formula of (b) (with `k = (4 - 1) / 3 = 1`) evaluates to `8`. -/
theorem involutionCount_three_of_card_four (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) :
    involutionCount F 3 = 7 ∧
      (involutionCount F 3 : ℤ) ≠ 2 + (1 : ℤ) * (2 ^ 3 - 2) := by
  have h := involutionCount_of_even_of_odd F 4 hcard (by decide) 3 1 rfl
  norm_num at h
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [h]
  norm_num

end ToeplitzInvolutionCounts
