/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.PolyCoeffs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

/-!
# Idempotents of `F[X] ⧸ (f)`

Primary-quotient claim plus the Chinese Remainder Theorem: `2 ^ r` idempotents.

A residue `g` (degree `< deg f`) is idempotent iff `f ∣ g * (g - 1)`. Write `f` as the product
of its primary parts `p ^ e` over the distinct monic irreducible factors `p`. An idempotent
residue is fixed by the set of primary parts dividing `g` (every other primary part divides
`g - 1`), and every subset arises by the Bezout identity for two coprime products. So the
idempotent residues are in bijection with the subsets of the factors.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid

namespace ToeplitzInvolutionCounts

namespace IdempotentPolyAux

variable {F : Type*} [Field F]

/-- The idempotent quadratic `X ^ 2 - X`, composed with `g`. -/
theorem comp_eq (g : F[X]) : (X ^ 2 - C 1 * X - C 0 : F[X]).comp g = g * (g - 1) := by
  simp only [sub_comp, pow_comp, X_comp, mul_comp, map_one, map_zero, one_comp, zero_comp]
  ring

/-- No non-unit divides both `a` and `a - 1`. -/
theorem not_dvd_both {q a : F[X]} (hq : ¬IsUnit q) (h1 : q ∣ a) (h2 : q ∣ a - 1) : False :=
  hq (isUnit_of_dvd_one (by simpa using dvd_sub h1 h2))

/-- A power of an irreducible dividing `a * (a - 1)` divides `a` or `a - 1`. -/
theorem pow_dvd_or_dvd {p a : F[X]} (hp : Irreducible p) (k : ℕ) (h : p ^ k ∣ a * (a - 1)) :
    p ^ k ∣ a ∨ p ^ k ∣ a - 1 := by
  by_cases hpa : p ∣ a
  · left
    have hc : IsCoprime p (a - 1) :=
      hp.coprime_iff_not_dvd.mpr fun h1 => not_dvd_both hp.not_isUnit hpa h1
    exact hc.pow_left.dvd_of_dvd_mul_right h
  · right
    exact (hp.coprime_iff_not_dvd.mpr hpa).pow_left.dvd_of_dvd_mul_left h

/-- `r` and `r %ₘ f` differ by a multiple of `f`. -/
theorem dvd_sub_modByMonic (r f : F[X]) : f ∣ r - r %ₘ f :=
  ⟨r /ₘ f, by linear_combination -(modByMonic_add_div r f)⟩

/-- Idempotence modulo `f` passes to congruent polynomials. -/
theorem dvd_idem_of_dvd_sub {f a b : F[X]} (hab : f ∣ a - b) (ha : f ∣ a * (a - 1)) :
    f ∣ b * (b - 1) := by
  have : b * (b - 1) = a * (a - 1) - (a - b) * (a + b - 1) := by ring
  rw [this]
  exact dvd_sub ha (dvd_mul_of_dvd_left hab _)

/-- The primary part `p ^ e` of `f` at a normalized factor `p` (`e` its multiplicity). -/
noncomputable def primary [DecidableEq F] (f p : F[X]) : F[X] :=
  p ^ (normalizedFactors f).count p

variable [DecidableEq F]

/-- A monic `f` is the product of its primary parts. -/
theorem prod_primary {f : F[X]} (hf : f.Monic) :
    ∏ p ∈ (normalizedFactors f).toFinset, primary f p = f := by
  unfold primary
  rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

theorem primary_dvd {f p : F[X]} (hf : f.Monic) (hp : p ∈ (normalizedFactors f).toFinset) :
    primary f p ∣ f := by
  conv_rhs => rw [← prod_primary hf]
  exact Finset.dvd_prod_of_mem _ hp

theorem primary_not_isUnit {f p : F[X]} (hp : p ∈ (normalizedFactors f).toFinset) :
    ¬IsUnit (primary f p) := by
  rw [Multiset.mem_toFinset] at hp
  unfold primary
  rw [isUnit_pow_iff (Multiset.count_pos.mpr hp).ne']
  exact (irreducible_of_normalized_factor p hp).not_isUnit

theorem primary_coprime {f p p' : F[X]} (hp : p ∈ (normalizedFactors f).toFinset)
    (hp' : p' ∈ (normalizedFactors f).toFinset) (hne : p ≠ p') :
    IsCoprime (primary f p) (primary f p') := by
  rw [Multiset.mem_toFinset] at hp hp'
  refine IsCoprime.pow ?_
  rw [(irreducible_of_normalized_factor p hp).coprime_iff_not_dvd]
  exact fun h => hne (normalizedFactors_eq_of_dvd f p hp p' hp' h)

/-- At a factor of `f ∣ g * (g - 1)`, the primary part divides `g` or `g - 1`. -/
theorem primary_dvd_or {f p g : F[X]} (hf : f.Monic) (hp : p ∈ (normalizedFactors f).toFinset)
    (hg : f ∣ g * (g - 1)) : primary f p ∣ g ∨ primary f p ∣ g - 1 :=
  pow_dvd_or_dvd (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)) _
    ((primary_dvd hf hp).trans hg)

/-- Two idempotent residues divisible by the same primary parts are congruent mod `f`. -/
theorem dvd_sub_of_same {f g h : F[X]} (hf : f.Monic) (hg : f ∣ g * (g - 1))
    (hh : f ∣ h * (h - 1))
    (hgh : ∀ p ∈ (normalizedFactors f).toFinset, primary f p ∣ g ↔ primary f p ∣ h) :
    f ∣ g - h := by
  conv_lhs => rw [← prod_primary hf]
  refine Finset.prod_dvd_of_coprime (fun p hp p' hp' hne => primary_coprime hp hp' hne) ?_
  intro p hp
  rcases primary_dvd_or hf hp hg with h1 | h1
  · exact dvd_sub h1 ((hgh p hp).mp h1)
  · rcases primary_dvd_or hf hp hh with h2 | h2
    · exact (not_dvd_both (primary_not_isUnit hp) ((hgh p hp).mpr h2) h1).elim
    · simpa using dvd_sub h1 h2

/-- CRT existence: every set `T` of factors is the set of factors whose primary parts divide
some idempotent residue `r` (`f ∣ r * (r - 1)`, `degree r < degree f`). -/
theorem exists_idempotent {f : F[X]} (hf : f.Monic) {T : Finset F[X]}
    (hT : T ⊆ (normalizedFactors f).toFinset) :
    ∃ r : F[X], r.degree < f.degree ∧ f ∣ r * (r - 1) ∧
      ∀ p ∈ (normalizedFactors f).toFinset, (primary f p ∣ r ↔ p ∈ T) := by
  set P := (normalizedFactors f).toFinset
  have hAB : IsCoprime (∏ p ∈ T, primary f p) (∏ p ∈ P \ T, primary f p) := by
    refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun p' hp' => ?_
    refine primary_coprime (hT hp) (Finset.mem_sdiff.mp hp').1 ?_
    rintro rfl
    exact (Finset.mem_sdiff.mp hp').2 hp
  have hfAB : (∏ p ∈ P \ T, primary f p) * ∏ p ∈ T, primary f p = f := by
    rw [Finset.prod_sdiff hT, prod_primary hf]
  obtain ⟨u, v, huv⟩ := hAB
  set A := ∏ p ∈ T, primary f p
  set B := ∏ p ∈ P \ T, primary f p
  have hsub := dvd_sub_modByMonic (u * A) f
  refine ⟨(u * A) %ₘ f, degree_modByMonic_lt _ hf, ?_, ?_⟩
  · refine dvd_idem_of_dvd_sub hsub ⟨-(u * v), ?_⟩
    linear_combination (u * A) * huv - (u * v) * hfAB
  · intro p hp
    have hsub' := (primary_dvd hf hp).trans hsub
    have key : primary f p ∣ (u * A) %ₘ f ↔ primary f p ∣ u * A :=
      ⟨fun h => by simpa using dvd_add h hsub', fun h => by simpa using dvd_sub h hsub'⟩
    rw [key]
    refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h) u⟩
    by_contra hpT
    have hB : primary f p ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
    have h1 : u * A - 1 = -(v * B) := by linear_combination huv
    refine not_dvd_both (primary_not_isUnit hp) h ?_
    rw [h1]
    exact (dvd_neg).mpr (dvd_mul_of_dvd_right hB v)

open Classical in
/-- The idempotent residues modulo a monic `f` of degree `n` number `2 ^ r`. -/
theorem card_idempotent_residues [Fintype F] (n : ℕ) {f : F[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) :
    (Finset.univ.filter fun c : Fin n → F =>
        f ∣ polyOfCoeffs n c * (polyOfCoeffs n c - 1)).card =
      2 ^ (normalizedFactors f).toFinset.card := by
  have hdegf : f.degree = n := by rw [degree_eq_natDegree hf.ne_zero, hdeg]
  rw [← Finset.card_powerset]
  refine Finset.card_nbij (fun c : Fin n → F => (normalizedFactors f).toFinset.filter
    fun p : F[X] => primary f p ∣ polyOfCoeffs n c) ?_ ?_ ?_
  · intro c _
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  · intro c hc d hd hcd
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hc hd
    apply polyOfCoeffs_injective n
    have key : ∀ p ∈ (normalizedFactors f).toFinset,
        primary f p ∣ polyOfCoeffs n c ↔ primary f p ∣ polyOfCoeffs n d := by
      intro p hp
      have := congrArg (p ∈ ·) hcd
      simpa [Finset.mem_filter, hp] using this
    have hlt : (polyOfCoeffs n c - polyOfCoeffs n d).degree < f.degree := by
      rw [hdegf]
      exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_polyOfCoeffs_lt n c) (degree_polyOfCoeffs_lt n d))
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_sub_of_same hf hc hd key) hlt)
  · intro T hT
    have hT' : T ⊆ (normalizedFactors f).toFinset := by simpa using hT
    obtain ⟨r, hr, hidem, hpr⟩ := exists_idempotent hf hT'
    have hc := polyOfCoeffs_coeff_of_degree_lt n r (hdegf ▸ hr)
    refine ⟨fun i => r.coeff i, ?_, ?_⟩
    · simpa [hc] using hidem
    · ext p
      simp only [Finset.mem_filter, hc]
      exact ⟨fun h => (hpr p h.1).mp h.2, fun h => ⟨hT' h, (hpr p (hT' h)).mpr h⟩⟩

end IdempotentPolyAux

open IdempotentPolyAux

/-- Over a finite field, the idempotents of `F[X] ⧸ (f)` (`f` monic of degree `n`)
number `2 ^ r` with `r` the number of distinct monic irreducible factors of `f`. -/
theorem polySolCount_idempotent (F : Type*) [Field F] [Fintype F] (n : ℕ) (f : F[X])
    (hf : f.Monic) (hdeg : f.natDegree = n) :
    polySolCount F n f (X ^ 2 - C 1 * X - C 0) = 2 ^ numMonicIrreducibleFactors f := by
  classical
  unfold polySolCount numMonicIrreducibleFactors
  simp_rw [comp_eq]
  exact card_idempotent_residues n hf hdeg

/-- `X ^ n` (`n ≥ 1`) has exactly one distinct monic irreducible factor. -/
theorem numMonicIrreducibleFactors_X_pow {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) :
    numMonicIrreducibleFactors (X ^ n : F[X]) = 1 := by
  classical
  unfold numMonicIrreducibleFactors
  rw [irreducible_X.normalizedFactors_pow, monic_X.normalize_eq_self]
  simp [Multiset.toFinset_replicate, show n ≠ 0 by omega]

end ToeplitzInvolutionCounts
