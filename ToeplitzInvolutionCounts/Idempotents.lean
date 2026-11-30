/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.CountTools
public import ToeplitzInvolutionCounts.IdempotentPoly
public import Mathlib.Tactic.NoncommRing

/-!
# Proposition 1 (idempotent companion)

The idempotent count for every finite field (master decomposition with
`Q = X ^ 2 - X`, `2 ^ r` idempotents in each `F[X] ⧸ (X ^ n - θ)`), and
`ι = φ` for odd `q` through `E ↦ 2E - 1`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

namespace Idempotents

open CountTools

open Classical in
theorem filter_quadratic_eq (F : Type*) [Field F] [Fintype F] (n : ℕ) (a b : F) :
    (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ T ^ 2 = a • T + b • (1 : Matrix (Fin n) (Fin n) F)) =
      Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ aeval T (X ^ 2 - C a * X - C b) = 0 := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aeval_quadratic_eq_zero_iff]

open Classical in
theorem idempotentCount_eq_card (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    idempotentCount F n = (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ T ^ 2 = (1 : F) • T + (0 : F) • (1 : Matrix (Fin n) (Fin n) F)).card := by
  unfold idempotentCount
  congr 1
  ext T
  simp

theorem numMonicIrreducibleFactors_X_sub_C {F : Type*} [Field F] (θ : F) :
    numMonicIrreducibleFactors (X ^ 1 - C θ) = 1 := by
  classical
  unfold numMonicIrreducibleFactors
  rw [pow_one, UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C θ)]
  simp

open Classical in
theorem card_idem_scalar (F : Type*) [Field F] [Fintype F] :
    (Finset.univ.filter fun c : F => c ^ 2 = 1 * c + 0).card = 2 := by
  have : (Finset.univ.filter fun c : F => c ^ 2 = 1 * c + 0) = {0, 1} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, one_mul, add_zero]
    constructor
    · intro h
      have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, h, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl) <;> simp
  rw [this, Finset.card_pair zero_ne_one]

open Classical in
/-- Proposition 1 for `n ≥ 2`, with the sum over the nonzero elements of `F`. -/
theorem idempotentCount_of_two_le (F : Type*) [Field F] [Fintype F] (n : ℕ) (h2 : 2 ≤ n) :
    (idempotentCount F n : ℤ) =
      2 + ∑ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
        ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C θ) - 2) := by
  rw [idempotentCount_eq_card, filter_quadratic_eq,
    card_toeplitz_aeval_quadratic F n h2 1 0 _ rfl,
    polySolCount_idempotent F n (X ^ n) (monic_X_pow n) (natDegree_X_pow n),
    numMonicIrreducibleFactors_X_pow n (by omega)]
  have hs : (Finset.univ.filter fun c : F =>
      (X ^ 2 - C 1 * X - C 0 : F[X]).eval c = 0).card = 2 := by
    refine Eq.trans ?_ (card_idem_scalar F)
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_quadratic_eq_zero_iff]
  rw [hs]
  have hθ : ∀ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
      ((polySolCount F n (X ^ n - C θ) (X ^ 2 - C 1 * X - C 0) : ℕ) : ℤ) - ((2 : ℕ) : ℤ) =
        (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C θ) - 2 := by
    intro θ _
    rw [polySolCount_idempotent F n _ (monic_X_pow_sub_C θ (by omega)) natDegree_X_pow_sub_C]
    push_cast
    ring
  rw [Finset.sum_congr rfl hθ]
  push_cast
  ring

end Idempotents

open Idempotents CountTools

/-- **Proposition 1.** For every finite field (odd or even `q`) and `n ≥ 1`,
`ι(n, q) = 2 + ∑_{θ ∈ 𝔽_q^×} (2 ^ {r_n(θ)} - 2)`. -/
theorem idempotentCount_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) :
    (idempotentCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) := by
  classical
  rw [sum_units_eq_sum_ne_zero (fun θ : F => (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C θ) - 2)]
  rcases Nat.lt_or_ge n 2 with h | h2
  · obtain rfl : n = 1 := by omega
    rw [Finset.sum_eq_zero (fun θ _ => by rw [numMonicIrreducibleFactors_X_sub_C]; norm_num)]
    rw [idempotentCount_eq_card, card_fin_one, card_idem_scalar]
    norm_num
  · convert idempotentCount_of_two_le F n h2

/-- **Proposition 1, odd `q`.** `ι(n, q) = φ(n, q)` (via `T ↦ (T + 1) / 2`). -/
theorem idempotentCount_eq_involutionCount_of_odd (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    idempotentCount F n = involutionCount F n := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd F q hcard hq
  unfold idempotentCount involutionCount
  refine Finset.card_bij (fun E _ => E + E - 1) ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
    refine ⟨fun i j k l h => ?_, ?_⟩
    · simp only [Matrix.sub_apply, Matrix.add_apply]
      rw [hE.1 i j k l h, CountTools.isToeplitz_one n i j k l h]
    · have key : (E + E - 1) ^ 2 = 1 + 4 • (E * E - E) := by noncomm_ring
      rw [key, ← pow_two, hE.2, sub_self, smul_zero, add_zero]
  · intro E _ E' _ h
    have h' : (2 : F) • E = (2 : F) • E' := by
      rw [two_smul, two_smul]; exact sub_left_injective h
    exact smul_right_injective _ h2 h'
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨(2 : F)⁻¹ • (T + 1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i j k l h => ?_, ?_⟩
      · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        rw [hT.1 i j k l h, CountTools.isToeplitz_one n i j k l h]
      · have hTT : (T + 1) * (T + 1) = (2 : F) • (T + 1) := by
          have : (T + 1) * (T + 1) = T * T + T + T + 1 := by noncomm_ring
          rw [this, ← pow_two, hT.2, two_smul]
          abel
        rw [pow_two, smul_mul_smul_comm, hTT, smul_smul,
          show (2 : F)⁻¹ * (2 : F)⁻¹ * 2 = (2 : F)⁻¹ by field_simp]
    · rw [← two_smul F, smul_smul, mul_inv_cancel₀ h2, one_smul, add_sub_cancel_right]

end ToeplitzInvolutionCounts
