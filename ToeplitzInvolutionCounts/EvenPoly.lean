/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.PolyCoeffs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Involutions of `F[X] ⧸ (X ^ n - θ)` in characteristic 2

`g = 1 + h` with `h ^ 2 = 0`: the counts `N_0 = q ^ ⌊n/2⌋`, `N_θ = q ^ (n/2)` or `1`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

namespace EvenPolyAux

theorem polyOfCoeffs_add {R : Type*} [Semiring R] (n : ℕ) (c d : Fin n → R) :
    polyOfCoeffs n (c + d) = polyOfCoeffs n c + polyOfCoeffs n d := by
  simp [polyOfCoeffs, add_mul, Finset.sum_add_distrib]

theorem polyOfCoeffs_sub {R : Type*} [Ring R] (n : ℕ) (c d : Fin n → R) :
    polyOfCoeffs n (c - d) = polyOfCoeffs n c - polyOfCoeffs n d := by
  simp [polyOfCoeffs, sub_mul, Finset.sum_sub_distrib]

/-- The coefficient vector `e₀` of the constant `1`. -/
theorem polyOfCoeffs_single_zero {R : Type*} [Semiring R] (n : ℕ) (hn : 0 < n) :
    polyOfCoeffs n (Pi.single (⟨0, hn⟩ : Fin n) (1 : R)) = 1 := by
  ext k
  rw [coeff_polyOfCoeffs, coeff_one]
  by_cases hk : k = 0
  · subst hk; simp [hn]
  · split_ifs with h
    · rw [Pi.single_apply, ite_eq_right_iff.2 (fun e => absurd (congrArg Fin.val e) hk)]
    · rfl

open Classical in
/-- Shifting `g ↦ g - 1` on coefficient vectors (`n ≥ 1`) preserves the count of a predicate. -/
theorem card_filter_sub_one (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 0 < n)
    (P : F[X] → Prop) :
    (Finset.univ.filter fun c : Fin n → F => P (polyOfCoeffs n c - 1)).card =
      (Finset.univ.filter fun c : Fin n → F => P (polyOfCoeffs n c)).card := by
  set e : Fin n → F := Pi.single (⟨0, hn⟩ : Fin n) 1 with he_def
  have he : polyOfCoeffs n e = 1 := polyOfCoeffs_single_zero (R := F) n hn
  refine Finset.card_bij (fun c _ => c - e) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rwa [polyOfCoeffs_sub, he]
  · intro a _ b _ h
    exact sub_left_injective h
  · intro c hc
    refine ⟨c + e, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rwa [polyOfCoeffs_add, he, add_sub_cancel_right]

open Classical in
/-- For monic `d` of degree `k ≤ n`, the vectors `c` with `d ∣ ∑ cᵢ Xⁱ` number `q ^ (n - k)`. -/
theorem card_filter_dvd (F : Type*) [Field F] [Fintype F] (n : ℕ) (d : F[X]) (hd : d.Monic)
    (hk : d.natDegree ≤ n) :
    (Finset.univ.filter fun c : Fin n → F => d ∣ polyOfCoeffs n c).card =
      Fintype.card F ^ (n - d.natDegree) := by
  set k := d.natDegree
  have hdeg : ∀ w : F[X], w.degree < (n - k : ℕ) → (d * w).degree < n := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe n
    · have hwn : w.natDegree < n - k := (natDegree_lt_iff_degree_lt hw0).2 hw
      refine (degree_le_natDegree).trans_lt ?_
      rw [hd.natDegree_mul' hw0]
      exact_mod_cast (by omega : k + w.natDegree < n)
  have hdeg' : ∀ w : F[X], (d * w).degree < n → w.degree < (n - k : ℕ) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, degree_zero]; exact WithBot.bot_lt_coe _
    · have h1 : (d * w).natDegree < n :=
        (natDegree_lt_iff_degree_lt (mul_ne_zero hd.ne_zero hw0)).2 hw
      rw [hd.natDegree_mul' hw0] at h1
      exact (natDegree_lt_iff_degree_lt hw0).1 (by omega)
  rw [show Fintype.card F ^ (n - k) = (Finset.univ : Finset (Fin (n - k) → F)).card by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]]
  symm
  refine Finset.card_bij (fun u _ => fun i : Fin n => (d * polyOfCoeffs (n - k) u).coeff i)
    ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [polyOfCoeffs_coeff_of_degree_lt n _ (hdeg _ (degree_polyOfCoeffs_lt _ _))]
    exact dvd_mul_right _ _
  · intro u _ v _ h
    have h' := congrArg (polyOfCoeffs n) h
    rw [polyOfCoeffs_coeff_of_degree_lt n _ (hdeg _ (degree_polyOfCoeffs_lt _ _)),
      polyOfCoeffs_coeff_of_degree_lt n _ (hdeg _ (degree_polyOfCoeffs_lt _ _))] at h'
    exact polyOfCoeffs_injective _ (mul_left_cancel₀ hd.ne_zero h')
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨w, hw⟩ := hc
    have hwdeg : w.degree < (n - k : ℕ) := hdeg' w (hw ▸ degree_polyOfCoeffs_lt n c)
    refine ⟨fun i => w.coeff i, Finset.mem_univ _, ?_⟩
    rw [polyOfCoeffs_coeff_of_degree_lt _ w hwdeg, ← hw]
    funext i
    exact coeff_polyOfCoeffs_fin n c i

/-- In characteristic 2, `Q ∘ g = (g - 1) ^ 2` for `Q = X ^ 2 - 1`. -/
theorem comp_involution {F : Type*} [Field F] (h2 : (2 : F) = 0) (g : F[X]) :
    (X ^ 2 - C 0 * X - C 1 : F[X]).comp g = (g - 1) ^ 2 := by
  have h2' : (2 : F[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  simp only [map_zero, zero_mul, sub_zero, sub_comp, pow_comp, X_comp, map_one, one_comp]
  linear_combination (g - 1) * h2'

open Classical in
/-- In characteristic 2, `polySolCount` of `X ^ 2 - 1` counts the `h` (`= g - 1`) of degree `< n`
with `f ∣ h ^ 2`. -/
theorem polySolCount_eq (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0) (n : ℕ)
    (hn : 0 < n) (f : F[X]) :
    polySolCount F n f (X ^ 2 - C 0 * X - C 1) =
      (Finset.univ.filter fun c : Fin n → F => f ∣ polyOfCoeffs n c ^ 2).card := by
  unfold polySolCount
  simp only [comp_involution h2]
  exact card_filter_sub_one F n hn (fun h => f ∣ h ^ 2)

theorem charP_two {F : Type*} [Field F] (h2 : (2 : F) = 0) : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2

theorem exists_sq_eq (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) = 0) (θ : F) :
    ∃ β : F, β ^ 2 = θ := by
  have : CharP F 2 := charP_two h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinj : Function.Injective fun x : F => x ^ (2 ^ 1) := iterateFrobenius_inj F 2 1
  obtain ⟨β, hβ⟩ := Finite.injective_iff_surjective.1 hinj θ
  exact ⟨β, by simpa using hβ⟩

end EvenPolyAux

open EvenPolyAux

open Classical in
/-- Characteristic `2`, `θ = 0`: `g ^ 2 = 1` has `q ^ t` solutions modulo `X ^ n`,
`t = ⌊n / 2⌋`. -/
theorem polySolCount_involution_X_pow_of_two_eq_zero (F : Type*) [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (n t : ℕ) (ht : n = 2 * t ∨ n = 2 * t + 1) :
    polySolCount F n (X ^ n) (X ^ 2 - C 0 * X - C 1) = Fintype.card F ^ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : t = 0 := by omega
    unfold polySolCount
    simp
  rw [polySolCount_eq F h2 n hn]
  have key : ∀ h : F[X], X ^ n ∣ h ^ 2 ↔ X ^ (n - t) ∣ h := by
    intro h
    by_cases h0 : h = 0
    · simp [h0]
    have hX : (X : F[X]) = X - C 0 := by simp
    rw [hX, ← le_rootMultiplicity_iff (pow_ne_zero 2 h0), ← le_rootMultiplicity_iff h0,
      pow_two, rootMultiplicity_mul (mul_ne_zero h0 h0)]
    omega
  simp only [key]
  rw [card_filter_dvd F n _ (monic_X_pow _) (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  congr 1
  omega

open Classical in
/-- Characteristic `2`, `θ ≠ 0`, `n = 2t ≥ 2`: `q ^ t` solutions modulo `X ^ n - θ`. -/
theorem polySolCount_involution_even_of_two_eq_zero (F : Type*) [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (θ : F) (hθ : θ ≠ 0) (t : ℕ) (ht : 1 ≤ t) :
    polySolCount F (2 * t) (X ^ (2 * t) - C θ) (X ^ 2 - C 0 * X - C 1) =
      Fintype.card F ^ t := by
  obtain ⟨β, hβ⟩ := exists_sq_eq F h2 θ
  have h2' : (2 : F[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  have hfac : X ^ (2 * t) - C θ = (X ^ t - C β) ^ 2 := by
    have hβC : C β ^ 2 = C θ := by rw [← C_pow, hβ]
    rw [pow_mul']
    linear_combination (-1 : F[X]) * hβC + (X ^ t * C β - C θ) * h2'
  rw [polySolCount_eq F h2 _ (by omega)]
  simp only [hfac, UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero]
  have hm : (X ^ t - C β).Monic := monic_X_pow_sub_C β (by omega)
  rw [card_filter_dvd F _ _ hm (by rw [natDegree_X_pow_sub_C]; omega), natDegree_X_pow_sub_C]
  congr 1
  omega

open Classical in
/-- Characteristic `2`, `θ ≠ 0`, `n = 2t + 1`: only `g = 1` modulo `X ^ n - θ`. -/
theorem polySolCount_involution_odd_of_two_eq_zero (F : Type*) [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (θ : F) (hθ : θ ≠ 0) (t : ℕ) :
    polySolCount F (2 * t + 1) (X ^ (2 * t + 1) - C θ) (X ^ 2 - C 0 * X - C 1) = 1 := by
  have hn : ((2 * t + 1 : ℕ) : F) ≠ 0 := by
    push_cast
    rw [h2, zero_mul, zero_add]
    exact one_ne_zero
  have hsf : Squarefree (X ^ (2 * t + 1) - C θ) := (separable_X_pow_sub_C θ hn hθ).squarefree
  rw [polySolCount_eq F h2 _ (by omega)]
  simp only [hsf.dvd_pow_iff_dvd two_ne_zero]
  have hm : (X ^ (2 * t + 1) - C θ).Monic := monic_X_pow_sub_C θ (by omega)
  rw [card_filter_dvd F _ _ hm (by rw [natDegree_X_pow_sub_C]), natDegree_X_pow_sub_C,
    Nat.sub_self, pow_zero]

end ToeplitzInvolutionCounts
