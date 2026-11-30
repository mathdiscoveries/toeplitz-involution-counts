/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite-field tools for counting irreducible factors

Shared interface for `PrimeSize` and `SmallSizes`: membership in the distinct
monic irreducible factors, the degree sum of a squarefree polynomial, the
Frobenius criterion for the degree of an irreducible polynomial over `𝔽_q`,
and the count of `d`-th powers in `𝔽_q^×`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid

namespace ToeplitzInvolutionCounts

open Classical in
/-- Over a field, the members of `normalizedFactors f` (`f ≠ 0`) are exactly the monic
irreducible divisors of `f`. -/
theorem mem_normalizedFactors_iff_monic_irreducible_dvd {F : Type*} [Field F] {f g : F[X]}
    (hf : f ≠ 0) :
    g ∈ normalizedFactors f ↔ g.Monic ∧ Irreducible g ∧ g ∣ f := by
  constructor
  · intro hg
    refine ⟨?_, irreducible_of_normalized_factor g hg, dvd_of_mem_normalizedFactors hg⟩
    have hg0 : g ≠ 0 := (irreducible_of_normalized_factor g hg).ne_zero
    rw [← normalize_normalized_factor g hg]
    exact monic_normalize hg0
  · rintro ⟨hm, hi, hd⟩
    obtain ⟨h, hh, hgh⟩ := exists_mem_normalizedFactors_of_dvd hf hi hd
    have hh0 : h ≠ 0 := (irreducible_of_normalized_factor h hh).ne_zero
    have hhm : h.Monic := by
      rw [← normalize_normalized_factor h hh]
      exact monic_normalize hh0
    rwa [eq_of_monic_of_associated hm hhm hgh]

open Classical in
/-- A squarefree monic polynomial has degree the sum of the degrees of its distinct monic
irreducible factors. -/
theorem natDegree_eq_sum_natDegree_normalizedFactors {F : Type*} [Field F] (f : F[X])
    (hf : f.Monic) (hsf : Squarefree f) :
    f.natDegree = ∑ g ∈ (normalizedFactors f).toFinset, g.natDegree := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hnd := (squarefree_iff_nodup_normalizedFactors hf0).1 hsf
  have hmon : ∀ g ∈ normalizedFactors f, g.Monic := fun g hg =>
    ((mem_normalizedFactors_iff_monic_irreducible_dvd hf0).1 hg).1
  have hprod : (normalizedFactors f).prod = f :=
    eq_of_monic_of_associated (by simpa using monic_multiset_prod_of_monic _ id hmon) hf
      (prod_normalizedFactors hf0)
  conv_lhs => rw [← hprod]
  rw [natDegree_multiset_prod_of_monic _ hmon, Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, hnd.dedup]

/-- **Frobenius criterion.** For an irreducible `g` over `𝔽_q` and the root `α` of `g` in
`F[X] ⧸ (g)`: `α ^ (q ^ d) = α ↔ deg g ∣ d`. -/
theorem root_pow_card_pow_eq_root_iff (F : Type*) [Field F] [Fintype F] (g : F[X])
    (hg : Irreducible g) (d : ℕ) :
    AdjoinRoot.root g ^ (Fintype.card F ^ d) = AdjoinRoot.root g ↔ g.natDegree ∣ d := by
  classical
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  have : Module.Finite F (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite F
  have hrank : Module.finrank F (AdjoinRoot g) = g.natDegree := pb.finrank
  have hpow : ∀ x : AdjoinRoot g,
      (FiniteField.frobeniusAlgHom F (AdjoinRoot g) ^ d) x = x ^ (Fintype.card F ^ d) := by
    intro x
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  rw [← hrank, ← FiniteField.orderOf_frobeniusAlgHom F (AdjoinRoot g), orderOf_dvd_iff_pow_eq_one,
    ← hpow]
  constructor
  · intro h
    exact AdjoinRoot.algHom_ext (by rw [h]; rfl)
  · intro h
    rw [h]; rfl

/-- For `d ∣ q - 1`, a nonzero `θ` is a `d`-th power iff `θ ^ ((q - 1) / d) = 1`. -/
theorem exists_pow_eq_iff_pow_eq_one (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (hd : d ∣ Fintype.card F - 1) (θ : F) (hθ : θ ≠ 0) :
    (∃ β : F, β ^ d = θ) ↔ θ ^ ((Fintype.card F - 1) / d) = 1 := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨e, he⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · have : Fintype.card F = 1 := by omega
      exact absurd this (Fintype.one_lt_card (α := F)).ne'
    · exact h
  have hediv : (Fintype.card F - 1) / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
  rw [hediv]
  constructor
  · rintro ⟨β, rfl⟩
    have hβ : β ≠ 0 := fun h => hθ (by rw [h, zero_pow hd0.ne'])
    rw [← pow_mul, ← he]
    exact FiniteField.pow_card_sub_one_eq_one β hβ
  · intro h
    classical
    -- In the cyclic group `Fˣ`, the image of `x ↦ x ^ d` is the kernel of `x ↦ x ^ e`.
    let u : Fˣ := Units.mk0 θ hθ
    have hcardU : Nat.card Fˣ = d * e := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, he]
    have hsub : (powMonoidHom d : Fˣ →* Fˣ).range ≤ (powMonoidHom e : Fˣ →* Fˣ).ker := by
      rintro _ ⟨x, rfl⟩
      simp only [MonoidHom.mem_ker, powMonoidHom_apply, ← pow_mul, ← hcardU]
      exact pow_card_eq_one'
    have hcardR := IsCyclic.card_powMonoidHom_range Fˣ d
    have hcardK := IsCyclic.card_powMonoidHom_ker Fˣ e
    rw [hcardU, Nat.gcd_eq_right (dvd_mul_right d e), Nat.mul_div_cancel_left _ hd0] at hcardR
    rw [hcardU, Nat.gcd_eq_right (dvd_mul_left e d)] at hcardK
    have heq : (powMonoidHom d : Fˣ →* Fˣ).range = (powMonoidHom e : Fˣ →* Fˣ).ker :=
      Subgroup.eq_of_le_of_card_ge hsub (by rw [hcardR, hcardK])
    have hu : u ∈ (powMonoidHom e : Fˣ →* Fˣ).ker := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      ext
      simpa [u] using h
    rw [← heq] at hu
    obtain ⟨x, hx⟩ := hu
    refine ⟨(x : F), ?_⟩
    have := congrArg Units.val hx
    simpa [u] using this

open Classical in
/-- For `0 < d ∣ q - 1`, the nonzero `d`-th powers number `(q - 1) / d`. -/
theorem card_pow_eq_mul (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd0 : 0 < d)
    (hd : d ∣ Fintype.card F - 1) :
    (Finset.univ.filter fun θ : F => θ ≠ 0 ∧ ∃ β : F, β ^ d = θ).card * d =
      Fintype.card F - 1 := by
  classical
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hcardR := IsCyclic.card_powMonoidHom_range Fˣ d
  rw [hcardU, Nat.gcd_eq_right hd] at hcardR
  have himg : (Finset.univ.filter fun θ : F => θ ≠ 0 ∧ ∃ β : F, β ^ d = θ) =
      ((powMonoidHom d : Fˣ →* Fˣ).range : Set Fˣ).toFinset.map
        ⟨fun u : Fˣ => (u : F), Units.val_injective⟩ := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Set.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_range, powMonoidHom_apply,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hθ, β, rfl⟩
      have hβ : β ≠ 0 := fun h => hθ (by rw [h, zero_pow (Nat.pos_iff_ne_zero.1 hd0)])
      exact ⟨Units.mk0 β hβ ^ d, ⟨Units.mk0 β hβ, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(x ^ d).ne_zero, (x : F), by simp⟩
  rw [himg, Finset.card_map, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  change Nat.card (powMonoidHom d : Fˣ →* Fˣ).range * d = _
  rw [hcardR, Nat.div_mul_cancel hd]

end ToeplitzInvolutionCounts
