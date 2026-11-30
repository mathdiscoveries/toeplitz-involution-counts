/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.OddChar
public import ToeplitzInvolutionCounts.Inseparable
public import ToeplitzInvolutionCounts.FiniteFieldTools
public import Mathlib.FieldTheory.KummerPolynomial

/-!
# Theorem 2 (prime sizes, odd `q`)

`r_ℓ(θ)` for prime `ℓ` via Frobenius orbits / degrees of irreducible factors.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts.PrimeSizeAux

open UniqueFactorizationMonoid

/-- An irreducible polynomial has exactly one distinct monic irreducible factor. -/
theorem numMonicIrreducibleFactors_of_irreducible {F : Type*} [Field F] {f : F[X]}
    (hf : Irreducible f) : numMonicIrreducibleFactors f = 1 := by
  classical
  unfold numMonicIrreducibleFactors
  rw [normalizedFactors_irreducible hf]
  simp

/-- A prime `ℓ` other than the characteristic is nonzero in `F`. -/
theorem natCast_ne_zero_of_ne_ringChar {F : Type*} [Field F] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) : (ℓ : F) ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hℓ).1 ((ringChar.spec F ℓ).1 h) with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact hℓp h1.symm

/-- For `β ≠ 0` and a prime `ℓ`, every monic irreducible factor `g ≠ X - β` of
`X ^ ℓ - β ^ ℓ` over `𝔽_q` has degree `ord_ℓ(q)`: its root is `β γ` with `γ` of order `ℓ`,
and `(β γ) ^ (q ^ d) = β γ ↔ q ^ d ≡ 1 (mod ℓ)`. -/
theorem natDegree_factor_eq_orderOf (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) {β : F} (hβ : β ≠ 0) {g : F[X]} (hgm : g.Monic) (hg : Irreducible g)
    (hdvd : g ∣ X ^ ℓ - C (β ^ ℓ)) (hne : g ≠ X - C β) :
    g.natDegree = orderOf (Fintype.card F : ZMod ℓ) := by
  have := Fact.mk hg
  have := Fact.mk hℓ
  set α := AdjoinRoot.root g
  set b : AdjoinRoot g := AdjoinRoot.of g β
  have hb : b ≠ 0 := (_root_.map_ne_zero _).2 hβ
  have hα : α ^ ℓ = b ^ ℓ := by
    have h0 := AdjoinRoot.mk_eq_zero.2 hdvd
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    rw [h0, map_pow]
  set γ := α * b⁻¹
  have hαγ : α = b * γ := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  have hγ0 : γ ≠ 0 := mul_ne_zero (fun h => hb (by rw [← pow_eq_zero_iff hℓ.ne_zero, ← hα,
    h, zero_pow hℓ.ne_zero])) (inv_ne_zero hb)
  have hγℓ : γ ^ ℓ = 1 := by
    rw [mul_pow, hα, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb)]
  have hγ1 : γ ≠ 1 := by
    intro h
    apply hne
    have hdvd' : g ∣ X - C β := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero]
      change α = b
      rw [hαγ, h, mul_one]
    exact eq_of_monic_of_associated hgm (monic_X_sub_C β)
      (hg.associated_of_dvd (irreducible_X_sub_C β) hdvd')
  have hord : orderOf γ = ℓ := orderOf_eq_prime hγℓ hγ1
  have key : ∀ d, g.natDegree ∣ d ↔ orderOf (Fintype.card F : ZMod ℓ) ∣ d := by
    intro d
    rw [← root_pow_card_pow_eq_root_iff F g hg d]
    have hq1 : 1 ≤ Fintype.card F ^ d := Nat.one_le_pow _ _ Fintype.card_pos
    have hbq : b ^ (Fintype.card F ^ d) = b := by
      rw [← map_pow, FiniteField.pow_card_pow]
    change α ^ _ = α ↔ _
    rw [hαγ, mul_pow, hbq, mul_right_inj' hb]
    rw [← Nat.sub_add_cancel hq1, pow_succ, mul_eq_right₀ hγ0, ← orderOf_dvd_iff_pow_eq_one,
      hord, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq1,
      Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

/-- For a prime `ℓ ≠ p` and `β ≠ 0`, with `o = ord_ℓ(q)`:
`1 + o (r_ℓ(β ^ ℓ) - 1) = ℓ` (one linear factor `X - β`, the others of degree `o`). -/
theorem one_add_orderOf_mul (F : Type*) [Field F] [Fintype F] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) {β : F} (hβ : β ≠ 0) :
    1 + orderOf (Fintype.card F : ZMod ℓ) *
        (numMonicIrreducibleFactors (X ^ ℓ - C (β ^ ℓ)) - 1) = ℓ := by
  classical
  have hf0 : (X ^ ℓ - C (β ^ ℓ) : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hℓ.pos _
  have hsf : Squarefree (X ^ ℓ - C (β ^ ℓ) : F[X]) :=
    (separable_X_pow_sub_C _ (natCast_ne_zero_of_ne_ringChar hℓ hℓp)
      (pow_ne_zero _ hβ)).squarefree
  have hdeg := natDegree_eq_sum_natDegree_normalizedFactors _
    (monic_X_pow_sub_C (β ^ ℓ) hℓ.ne_zero) hsf
  rw [natDegree_X_pow_sub_C] at hdeg
  have hmem : X - C β ∈ (normalizedFactors (X ^ ℓ - C (β ^ ℓ))).toFinset := by
    rw [Multiset.mem_toFinset, mem_normalizedFactors_iff_monic_irreducible_dvd hf0]
    refine ⟨monic_X_sub_C β, irreducible_X_sub_C β, ?_⟩
    rw [dvd_iff_isRoot]
    simp
  rw [← Finset.add_sum_erase _ _ hmem, Finset.sum_congr rfl (g := fun _ =>
    orderOf (Fintype.card F : ZMod ℓ)), Finset.sum_const, Finset.card_erase_of_mem hmem,
    natDegree_X_sub_C, smul_eq_mul] at hdeg
  · unfold numMonicIrreducibleFactors
    rw [mul_comm]
    exact hdeg.symm
  · intro g hg
    rw [Finset.mem_erase, Multiset.mem_toFinset,
      mem_normalizedFactors_iff_monic_irreducible_dvd hf0] at hg
    exact natDegree_factor_eq_orderOf F hℓ hβ hg.2.1 hg.2.2.1 hg.2.2.2 hg.1

end ToeplitzInvolutionCounts.PrimeSizeAux

namespace ToeplitzInvolutionCounts

open PrimeSizeAux

/-- **Theorem 2(a).** For odd `q` and the prime `ℓ = p`: `r_p(θ) = 1` for every
`θ ∈ 𝔽_q^×`, and `φ(p, q) = 2`. -/
theorem involutionCount_char (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ = ringChar F) :
    (∀ θ : F, θ ≠ 0 → numMonicIrreducibleFactors (X ^ ℓ - C θ) = 1) ∧
      involutionCount F ℓ = 2 := by
  classical
  have hr : ∀ θ : F, θ ≠ 0 → numMonicIrreducibleFactors (X ^ ℓ - C θ) = 1 := by
    intro θ hθ
    have hm : ¬ ringChar F ∣ 1 := by
      rw [← hℓp]
      exact hℓ.not_dvd_one
    obtain ⟨⟨β, hβ, -⟩, h⟩ := xPow_sub_C_inseparable F q hcard hq ℓ 1 1 hℓ.one_lt.le
      (by rw [pow_one, mul_one, hℓp]) hm θ hθ
    rw [(h β hβ).2.2.2, pow_one]
    exact numMonicIrreducibleFactors_of_irreducible (irreducible_X_sub_C β)
  refine ⟨hr, ?_⟩
  have h := involutionCount_of_odd F q hcard hq ℓ hℓ.one_lt.le
  rw [Finset.sum_eq_zero (fun θ _ => by rw [hr _ θ.ne_zero]; norm_num), add_zero] at h
  exact_mod_cast h

/-- **Theorem 2(b).** For odd `q`, a prime `ℓ ≠ p` with `ℓ ∣ q - 1`, written
`q = ℓ k + 1`: `φ(ℓ, q) = 2 + k (2 ^ ℓ - 2)`, where `k = (q - 1) / ℓ`. -/
theorem involutionCount_prime_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (k : ℕ) (hk : q = ℓ * k + 1) :
    (involutionCount F ℓ : ℤ) = 2 + (k : ℤ) * (2 ^ ℓ - 2) := by
  classical
  have ho : orderOf (Fintype.card F : ZMod ℓ) = 1 := by
    rw [orderOf_eq_one_iff, hcard, hk]
    simp
  have hr : ∀ θ : F, θ ≠ 0 → numMonicIrreducibleFactors (X ^ ℓ - C θ) =
      if ∃ β : F, β ^ ℓ = θ then ℓ else 1 := by
    intro θ hθ
    split_ifs with hpow
    · obtain ⟨β, rfl⟩ := hpow
      have := one_add_orderOf_mul F hℓ hℓp (pow_ne_zero_iff hℓ.ne_zero |>.1 hθ)
      rw [ho] at this
      have := hℓ.two_le
      omega
    · push Not at hpow
      exact numMonicIrreducibleFactors_of_irreducible (X_pow_sub_C_irreducible_of_prime hℓ hpow)
  have hcardk : (Finset.univ.filter fun θ : F => θ ≠ 0 ∧ ∃ β : F, β ^ ℓ = θ).card = k := by
    have h := card_pow_eq_mul F ℓ hℓ.pos (by rw [hcard, hk]; simp)
    rw [hcard, hk, Nat.add_sub_cancel, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos (by convert h)
  rw [involutionCount_of_odd F q hcard hq ℓ hℓ.one_lt.le,
    CountTools.sum_units_eq_sum_ne_zero (fun θ : F =>
      (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ ℓ - C θ) - 2),
    Finset.sum_congr rfl (g := fun θ : F =>
      if ∃ β : F, β ^ ℓ = θ then (2 : ℤ) ^ ℓ - 2 else 0), ← Finset.sum_filter,
    Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  · congr 2
    exact_mod_cast hcardk
  · intro θ hθ
    rw [Finset.mem_filter] at hθ
    rw [hr θ hθ.2]
    split_ifs <;> norm_num

/-- **Theorem 2(c).** For odd `q`, a prime `ℓ ≠ p` with `ℓ ∤ q - 1`, and
`o = ord_ℓ(q)` with `ℓ - 1 = o s`:
`φ(ℓ, q) = 2 + (q - 1)(2 ^ (1 + s) - 2)`, where `s = (ℓ - 1) / o`. -/
theorem involutionCount_prime_not_dvd (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ ringChar F) (hndvd : ¬ (ℓ : ℤ) ∣ (q : ℤ) - 1) (o : ℕ)
    (ho : o = orderOf (q : ZMod ℓ)) (s : ℕ) (hs : ℓ = o * s + 1) :
    (involutionCount F ℓ : ℤ) = 2 + ((q : ℤ) - 1) * (2 ^ (1 + s) - 2) := by
  classical
  have hq1 : 1 ≤ q := hq.pos
  have hcop : (Nat.card Fˣ).Coprime ℓ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    refine ((Nat.Prime.coprime_iff_not_dvd hℓ).2 fun h => hndvd ?_).symm
    rw [← Nat.cast_one, ← Nat.cast_sub hq1]
    exact Int.natCast_dvd_natCast.2 h
  have ho0 : 0 < o := by
    rcases Nat.eq_zero_or_pos o with h | h
    · rw [h, zero_mul, zero_add] at hs
      exact absurd hs hℓ.one_lt.ne'
    · exact h
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_add] at hs
    exact hℓ.one_lt.ne' hs
  have hr : ∀ θ : Fˣ, numMonicIrreducibleFactors (X ^ ℓ - C (θ : F)) = 1 + s := by
    intro θ
    have hβ : (((powCoprime hcop).symm θ : Fˣ) : F) ^ ℓ = θ := by
      rw [← Units.val_pow_eq_pow_val, ← powCoprime_apply hcop, Equiv.apply_symm_apply]
    have h := one_add_orderOf_mul F hℓ hℓp ((powCoprime hcop).symm θ).ne_zero
    rw [hβ, hcard, ← ho] at h
    have h2 : o * (numMonicIrreducibleFactors (X ^ ℓ - C (θ : F)) - 1) = o * s := by omega
    have h3 := Nat.eq_of_mul_eq_mul_left ho0 h2
    omega
  rw [involutionCount_of_odd F q hcard hq ℓ hℓ.one_lt.le,
    Finset.sum_congr rfl (fun θ _ => by rw [hr θ]), Finset.sum_const, Finset.card_univ,
    Fintype.card_units, hcard, nsmul_eq_mul, Nat.cast_sub hq1, Nat.cast_one]

end ToeplitzInvolutionCounts
