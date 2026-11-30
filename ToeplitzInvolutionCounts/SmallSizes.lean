/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.PrimeSize

/-!
# Corollary 2 (small sizes, odd `q`)

`φ(n, q)` for `n = 2, 3, 4, 5` and the breakdown of the extrapolation at `n = 5`.

`n = 2, 3, 5` are prime and follow from Theorem 2. For `n = 4` the module computes
`r_4(θ)` for every `θ ∈ 𝔽_q^×` from the degrees of the irreducible factors of
`X ^ 4 - θ`: by the Frobenius criterion, a factor `g` with root `α` (`α ^ 4 = θ`) has
`deg g ∣ d` iff `α ^ (q ^ d - 1) = 1`, a power of `θ` whenever `4 ∣ q ^ d - 1`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts.SmallSizesAux

open UniqueFactorizationMonoid

/-! ### The characteristic -/

/-- For a prime `ℓ`, the characteristic is `ℓ` iff `ℓ ∣ q`. -/
theorem ringChar_eq_iff_dvd_card {F : Type*} [Field F] [Fintype F] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ringChar F = ℓ ↔ ℓ ∣ Fintype.card F := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  rw [hn]
  refine ⟨?_, fun h => ((Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow h)).symm⟩
  rintro rfl
  exact dvd_pow_self _ n.ne_zero

theorem ringChar_eq_iff_natCast_eq_zero {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) : ringChar F = ℓ ↔ (Fintype.card F : ZMod ℓ) = 0 := by
  rw [ringChar_eq_iff_dvd_card hℓ, ZMod.natCast_eq_zero_iff]

theorem ringChar_ne_two {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    ringChar F ≠ 2 := by
  rw [Ne, ringChar_eq_iff_dvd_card Nat.prime_two]
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := hq
  omega

/-! ### Factor counts from factor degrees -/

open Classical in
theorem mem_factors_iff {F : Type*} [Field F] {f g : F[X]} (hf : f ≠ 0) :
    g ∈ (normalizedFactors f).toFinset ↔ g.Monic ∧ Irreducible g ∧ g ∣ f := by
  rw [Multiset.mem_toFinset, mem_normalizedFactors_iff_monic_irreducible_dvd hf]

/-- If every monic irreducible factor of a squarefree monic `f` has degree `k`, then
`r(f) k = deg f`. -/
theorem numMonicIrreducibleFactors_mul_of_forall {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hsf : Squarefree f) {k : ℕ}
    (hk : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → g.natDegree = k) :
    numMonicIrreducibleFactors f * k = f.natDegree := by
  classical
  have hS : ∀ g ∈ (normalizedFactors f).toFinset, g.natDegree = k := fun g hg => by
    obtain ⟨h1, h2, h3⟩ := (mem_factors_iff hf.ne_zero).1 hg
    exact hk g h1 h2 h3
  rw [natDegree_eq_sum_natDegree_normalizedFactors f hf hsf, Finset.sum_const_nat hS,
    numMonicIrreducibleFactors]

/-- A squarefree monic quartic whose monic irreducible factors all have degree `≥ 3` is
irreducible: `r(f) = 1`. -/
theorem numMonicIrreducibleFactors_eq_one_of_forall {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hsf : Squarefree f) (hdeg : f.natDegree = 4)
    (h3 : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → 3 ≤ g.natDegree) :
    numMonicIrreducibleFactors f = 1 := by
  classical
  have hsum := natDegree_eq_sum_natDegree_normalizedFactors f hf hsf
  have hle := Finset.card_nsmul_le_sum (normalizedFactors f).toFinset
    (fun g : F[X] => g.natDegree) 3 fun g hg => by
      obtain ⟨h1, h2, h3'⟩ := (mem_factors_iff hf.ne_zero).1 hg
      exact h3 g h1 h2 h3'
  have hne : (normalizedFactors f).toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    omega
  rw [smul_eq_mul, ← hsum, hdeg] at hle
  have := Finset.card_pos.2 hne
  rw [numMonicIrreducibleFactors]
  omega

/-- A squarefree monic quartic whose monic irreducible factors have degree `1` or `2`, with
at least one of each, has `r(f) = 3`. -/
theorem numMonicIrreducibleFactors_eq_three_of_forall {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hsf : Squarefree f) (hdeg : f.natDegree = 4)
    (h12 : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → g.natDegree = 1 ∨ g.natDegree = 2)
    {g₁ g₂ : F[X]} (h₁ : g₁.Monic ∧ Irreducible g₁ ∧ g₁ ∣ f) (hd₁ : g₁.natDegree = 1)
    (h₂ : g₂.Monic ∧ Irreducible g₂ ∧ g₂ ∣ f) (hd₂ : g₂.natDegree = 2) :
    numMonicIrreducibleFactors f = 3 := by
  classical
  have hsum := natDegree_eq_sum_natDegree_normalizedFactors f hf hsf
  set S := (normalizedFactors f).toFinset with hS
  have hsum' : ∑ g ∈ S, g.natDegree = ∑ g ∈ S, (1 + if g.natDegree = 2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨m, i, d⟩ := (mem_factors_iff hf.ne_zero).1 hg
    rcases h12 g m i d with h | h <;> simp [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
    Nat.cast_id] at hsum'
  have hc := Finset.card_filter_add_card_filter_not (s := S) fun g : F[X] => g.natDegree = 2
  have hp2 : 0 < (S.filter fun g : F[X] => g.natDegree = 2).card :=
    Finset.card_pos.2 ⟨g₂, Finset.mem_filter.2 ⟨(mem_factors_iff hf.ne_zero).2 h₂, hd₂⟩⟩
  have hp1 : 0 < (S.filter fun g : F[X] => ¬ g.natDegree = 2).card :=
    Finset.card_pos.2 ⟨g₁, Finset.mem_filter.2 ⟨(mem_factors_iff hf.ne_zero).2 h₁, by omega⟩⟩
  show S.card = 3
  omega

/-! ### The Frobenius criterion for a factor of `X ^ n - θ` -/

/-- In `F[X] ⧸ (g)` for a divisor `g` of `X ^ n - θ`, the root `α` of `g` has `α ^ n = θ`. -/
theorem root_pow_of_dvd {F : Type*} [Field F] {g : F[X]} {n : ℕ} {θ : F}
    (hdvd : g ∣ X ^ n - C θ) : AdjoinRoot.root g ^ n = AdjoinRoot.of g θ := by
  have h := AdjoinRoot.mk_eq_zero.2 hdvd
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h

theorem of_eq_one_iff {F : Type*} [Field F] {g : F[X]} (hg : Irreducible g) {x : F} :
    AdjoinRoot.of g x = 1 ↔ x = 1 := by
  have := Fact.mk hg
  exact map_eq_one_iff _ (AdjoinRoot.of g).injective

/-- For an irreducible factor `g` of `X ^ n - θ` (`n ≠ 0`, `θ ≠ 0`) with root `α`:
`deg g ∣ d ↔ α ^ (q ^ d - 1) = 1`. -/
theorem natDegree_dvd_iff_root_pow {F : Type*} [Field F] [Fintype F] {g : F[X]}
    (hg : Irreducible g) {n : ℕ} (hn : n ≠ 0) {θ : F} (hθ : θ ≠ 0) (hdvd : g ∣ X ^ n - C θ)
    (d : ℕ) : g.natDegree ∣ d ↔ AdjoinRoot.root g ^ (Fintype.card F ^ d - 1) = 1 := by
  have := Fact.mk hg
  have hα : AdjoinRoot.root g ≠ 0 := by
    intro h0
    have h := root_pow_of_dvd hdvd
    rw [h0, zero_pow hn, eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at h
    exact hθ h
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card F ^ d = N + 1 :=
    ⟨_, (Nat.sub_add_cancel (Nat.one_le_pow d _ Fintype.card_pos)).symm⟩
  rw [← root_pow_card_pow_eq_root_iff F g hg d, hN, Nat.add_sub_cancel, pow_succ]
  exact mul_eq_right₀ hα

/-- **Frobenius criterion, `θ`-form.** If `q ^ d - 1 = n m`, an irreducible factor `g` of
`X ^ n - θ` has `deg g ∣ d ↔ θ ^ m = 1`. -/
theorem natDegree_dvd_iff_pow_eq_one {F : Type*} [Field F] [Fintype F] {g : F[X]}
    (hg : Irreducible g) {n : ℕ} (hn : n ≠ 0) {θ : F} (hθ : θ ≠ 0) (hdvd : g ∣ X ^ n - C θ)
    (d m : ℕ) (hm : Fintype.card F ^ d - 1 = n * m) : g.natDegree ∣ d ↔ θ ^ m = 1 := by
  rw [natDegree_dvd_iff_root_pow hg hn hθ hdvd, hm, pow_mul, root_pow_of_dvd hdvd, ← map_pow,
    of_eq_one_iff hg]

/-- If `(q ^ d - 1) e = n m` and the irreducible factor `g` of `X ^ n - θ` has
`deg g ∣ d`, then `θ ^ m = 1`. -/
theorem pow_eq_one_of_natDegree_dvd {F : Type*} [Field F] [Fintype F] {g : F[X]}
    (hg : Irreducible g) {n : ℕ} (hn : n ≠ 0) {θ : F} (hθ : θ ≠ 0) (hdvd : g ∣ X ^ n - C θ)
    {d : ℕ} (hd : g.natDegree ∣ d) (e m : ℕ) (hm : (Fintype.card F ^ d - 1) * e = n * m) :
    θ ^ m = 1 := by
  have h := (natDegree_dvd_iff_root_pow hg hn hθ hdvd d).1 hd
  rw [← of_eq_one_iff hg, map_pow, ← root_pow_of_dvd hdvd, ← pow_mul, ← hm, pow_mul, h,
    one_pow]

/-! ### `r_4(θ)` -/

/-- `X ^ 2 + c` is irreducible when `-c` is not a square. -/
theorem irreducible_X_sq_add_C {F : Type*} [Field F] {c : F} (h : ∀ x : F, x ^ 2 ≠ -c) :
    Irreducible (X ^ 2 + C c) := by
  have hm : (X ^ 2 + C c : F[X]).Monic := monic_X_pow_add_C c two_ne_zero
  have hdeg : (X ^ 2 + C c : F[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [hm.irreducible_iff_lt_natDegree_lt fun h1 => by rw [h1, natDegree_one] at hdeg; omega]
  intro g hg hgdeg hdvd
  rw [hdeg, Finset.mem_Ioc] at hgdeg
  have hg1 : g.natDegree = 1 := by omega
  have hr : (X ^ 2 + C c).IsRoot (-g.coeff 0) := by
    rw [← dvd_iff_isRoot, C_neg, sub_neg_eq_add, ← hg.eq_X_add_C hg1]
    exact hdvd
  apply h (-g.coeff 0)
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hr
  linear_combination hr

theorem squarefree_X_pow_four_sub_C {F : Type*} [Field F] {θ : F} (h2 : (2 : F) ≠ 0)
    (hθ : θ ≠ 0) : Squarefree (X ^ 4 - C θ) :=
  (separable_X_pow_sub_C θ (by rw [show ((4 : ℕ) : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
    hθ).squarefree

theorem neg_one_pow_ne_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {e : ℕ} (he : Odd e) :
    (-1 : F) ^ e ≠ 1 := by
  rw [he.neg_one_pow]
  intro h
  exact h2 (by linear_combination -h)

open Classical in
/-- `r_4(θ)` for `q = 4k + 1`: `4` if `θ` is a fourth power (`θ ^ k = 1`), `2` if `θ` is a
square but not a fourth power, and `1` (irreducible) if `θ` is not a square. -/
theorem r4_of_card_eq_four_mul_add_one {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : Fintype.card F = 4 * k + 1) {θ : F} (hθ : θ ≠ 0) :
    numMonicIrreducibleFactors (X ^ 4 - C θ) =
      if θ ^ k = 1 then 4 else if θ ^ (2 * k) = 1 then 2 else 1 := by
  have h2 : (2 : F) ≠ 0 := CountTools.two_ne_zero_of_odd F _ hk ⟨2 * k, by omega⟩
  have hf : (X ^ 4 - C θ).Monic := monic_X_pow_sub_C θ (by norm_num)
  have hsf := squarefree_X_pow_four_sub_C h2 hθ
  have hdeg : (X ^ 4 - C θ).natDegree = 4 := natDegree_X_pow_sub_C
  have hd1 : ∀ g : F[X], Irreducible g → g ∣ X ^ 4 - C θ → (g.natDegree ∣ 1 ↔ θ ^ k = 1) :=
    fun g hg hdvd => natDegree_dvd_iff_pow_eq_one hg (by norm_num) hθ hdvd 1 k
      (by rw [hk, pow_one, Nat.add_sub_cancel])
  have hd2 : ∀ g : F[X], Irreducible g → g ∣ X ^ 4 - C θ →
      (g.natDegree ∣ 2 ↔ (θ ^ (2 * k)) ^ (2 * k + 1) = 1) := fun g hg hdvd => by
    rw [← pow_mul]
    exact natDegree_dvd_iff_pow_eq_one hg (by norm_num) hθ hdvd 2 _
      (by rw [hk, show (4 * k + 1) ^ 2 = 4 * (2 * k * (2 * k + 1)) + 1 by ring,
        Nat.add_sub_cancel])
  split_ifs with h1 h1'
  · have := numMonicIrreducibleFactors_mul_of_forall hf hsf (k := 1) fun g _ hg hdvd =>
      Nat.dvd_one.1 ((hd1 g hg hdvd).2 h1)
    omega
  · have := numMonicIrreducibleFactors_mul_of_forall hf hsf (k := 2) fun g _ hg hdvd => by
      rcases (Nat.dvd_prime Nat.prime_two).1 ((hd2 g hg hdvd).2 (by rw [h1', one_pow])) with
        h | h
      · exact absurd ((hd1 g hg hdvd).1 (by rw [h])) h1
      · exact h
    omega
  · have hsq : (θ ^ (2 * k)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * k * 2 = Fintype.card F - 1 by omega,
        FiniteField.pow_card_sub_one_eq_one θ hθ]
    have hneg := (sq_eq_one_iff.1 hsq).resolve_left h1'
    refine numMonicIrreducibleFactors_eq_one_of_forall hf hsf hdeg fun g _ hg hdvd => ?_
    have hn2 : ¬ g.natDegree ∣ 2 := by
      rw [hd2 g hg hdvd, hneg]
      exact neg_one_pow_ne_one h2 ⟨k, rfl⟩
    have hpos := hg.natDegree_pos
    by_contra hlt
    interval_cases h : g.natDegree <;> simp at hn2

open Classical in
/-- `r_4(θ)` for `q = 4k + 3`: `3` if `θ` is a square (`θ ^ (2k+1) = 1`), else `2`. -/
theorem r4_of_card_eq_four_mul_add_three {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : Fintype.card F = 4 * k + 3) {θ : F} (hθ : θ ≠ 0) :
    numMonicIrreducibleFactors (X ^ 4 - C θ) = if θ ^ (2 * k + 1) = 1 then 3 else 2 := by
  have h2 : (2 : F) ≠ 0 := CountTools.two_ne_zero_of_odd F _ hk ⟨2 * k + 1, by omega⟩
  have hf : (X ^ 4 - C θ).Monic := monic_X_pow_sub_C θ (by norm_num)
  have hsf := squarefree_X_pow_four_sub_C h2 hθ
  have hdeg : (X ^ 4 - C θ).natDegree = 4 := natDegree_X_pow_sub_C
  have hq1 : Fintype.card F - 1 = 2 * (2 * k + 1) := by omega
  have hd2 : ∀ g : F[X], Irreducible g → g ∣ X ^ 4 - C θ → g.natDegree ∣ 2 := fun g hg hdvd =>
    (natDegree_dvd_iff_pow_eq_one hg (by norm_num) hθ hdvd 2 ((4 * k + 2) * (k + 1))
      (by rw [hk, show (4 * k + 3) ^ 2 = 4 * ((4 * k + 2) * (k + 1)) + 1 by ring,
        Nat.add_sub_cancel])).2
      (by rw [pow_mul, show 4 * k + 2 = Fintype.card F - 1 by omega,
        FiniteField.pow_card_sub_one_eq_one θ hθ, one_pow])
  have hd1 : ∀ g : F[X], Irreducible g → g ∣ X ^ 4 - C θ → g.natDegree ∣ 1 →
      θ ^ (2 * k + 1) = 1 := fun g hg hdvd h =>
    pow_eq_one_of_natDegree_dvd hg (by norm_num) hθ hdvd h 2 (2 * k + 1)
      (by rw [pow_one, hq1]; ring)
  have hneg : (-1 : F) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  split_ifs with h
  · -- `θ = γ ^ 4`; `X ^ 4 - θ = (X - γ) (X + γ) (X ^ 2 + γ ^ 2)`.
    obtain ⟨β, hβ⟩ := (exists_pow_eq_iff_pow_eq_one F 2 ⟨2 * k + 1, hq1⟩ θ hθ).2
      (by rwa [hq1, Nat.mul_div_cancel_left _ two_pos])
    have hβ0 : β ≠ 0 := by rintro rfl; exact hθ (by rw [← hβ]; ring)
    obtain ⟨δ, hδ2, hδ⟩ : ∃ δ : F, δ ^ 2 = θ ∧ δ ^ (2 * k + 1) = 1 := by
      have hsq : (β ^ (2 * k + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← hq1, FiniteField.pow_card_sub_one_eq_one β hβ0]
      rcases sq_eq_one_iff.1 hsq with h1 | h1
      · exact ⟨β, hβ, h1⟩
      · exact ⟨-β, by rw [neg_sq, hβ], by rw [neg_pow, hneg, h1]; ring⟩
    have hδ0 : δ ≠ 0 := by rintro rfl; exact hθ (by rw [← hδ2]; ring)
    obtain ⟨γ, hγ⟩ := (exists_pow_eq_iff_pow_eq_one F 2 ⟨2 * k + 1, hq1⟩ δ hδ0).2
      (by rwa [hq1, Nat.mul_div_cancel_left _ two_pos])
    have hγ4 : γ ^ 4 = θ := by rw [← hδ2, ← hγ]; ring
    have hγ0 : γ ≠ 0 := by rintro rfl; exact hθ (by rw [← hγ4]; ring)
    have hns : ∀ x : F, x ^ 2 ≠ -(γ ^ 2) := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hγ0 ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination hx))
      have h1 : (x / γ) ^ 2 = -1 := by
        rw [div_pow, hx, neg_div, div_self (pow_ne_zero 2 hγ0)]
      have h3 := FiniteField.pow_card_sub_one_eq_one (x / γ) (div_ne_zero hx0 hγ0)
      rw [hq1, pow_mul, h1, hneg] at h3
      exact h2 (by linear_combination -h3)
    refine numMonicIrreducibleFactors_eq_three_of_forall hf hsf hdeg
      (fun g _ hg hdvd => (Nat.dvd_prime Nat.prime_two).1 (hd2 g hg hdvd))
      (g₁ := X - C γ) ⟨monic_X_sub_C γ, irreducible_X_sub_C γ, dvd_iff_isRoot.2 ?_⟩
      (natDegree_X_sub_C γ) (g₂ := X ^ 2 + C (γ ^ 2))
      ⟨monic_X_pow_add_C _ two_ne_zero, irreducible_X_sq_add_C hns,
        ⟨X ^ 2 - C (γ ^ 2), by rw [← hγ4, C_pow, C_pow]; ring⟩⟩ natDegree_X_pow_add_C
    simp [hγ4]
  · have := numMonicIrreducibleFactors_mul_of_forall hf hsf (k := 2) fun g _ hg hdvd => by
      rcases (Nat.dvd_prime Nat.prime_two).1 (hd2 g hg hdvd) with h' | h'
      · exact absurd (hd1 g hg hdvd (by rw [h'])) h
      · exact h'
    omega

/-! ### Counting `d`-th powers -/

open Classical in
/-- For `q - 1 = d e` (`0 < d`), the nonzero `θ` with `θ ^ e = 1` (the `d`-th powers)
number `e`. -/
theorem card_pow_eq_one {F : Type*} [Field F] [Fintype F] {d e : ℕ} (hd0 : 0 < d)
    (hde : Fintype.card F - 1 = d * e) :
    (Finset.univ.filter fun θ : F => θ ≠ 0 ∧ θ ^ e = 1).card = e := by
  have hd : d ∣ Fintype.card F - 1 := ⟨e, hde⟩
  have h := card_pow_eq_mul F d hd0 hd
  have hfilt : (Finset.univ.filter fun θ : F => θ ≠ 0 ∧ ∃ β : F, β ^ d = θ) =
      Finset.univ.filter fun θ : F => θ ≠ 0 ∧ θ ^ e = 1 :=
    Finset.filter_congr fun θ _ => and_congr_right fun hθ => by
      rw [exists_pow_eq_iff_pow_eq_one F d hd θ hθ, hde, Nat.mul_div_cancel_left _ hd0]
  rw [hfilt, hde] at h
  exact Nat.eq_of_mul_eq_mul_left hd0 ((mul_comm _ _).trans h)

end ToeplitzInvolutionCounts.SmallSizesAux

namespace ToeplitzInvolutionCounts

open SmallSizesAux

/-- **Corollary 2(1).** For odd `q`, `φ(2, q) = q + 1`. -/
theorem involutionCount_two_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 2 : ℤ) = (q : ℤ) + 1 := by
  obtain ⟨k, hk⟩ := id hq
  have hp : 2 ≠ ringChar F := fun h => ringChar_ne_two (hcard ▸ hq) h.symm
  rw [involutionCount_prime_dvd F q hcard hq 2 Nat.prime_two hp k hk, hk]
  push_cast
  ring

/-- **Corollary 2(2).** For odd `q`, `φ(3, q) = 2q` if `p ≠ 3` and
`φ(3, q) = 2` if `p = 3`. -/
theorem involutionCount_three_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (ringChar F ≠ 3 → involutionCount F 3 = 2 * q) ∧
      (ringChar F = 3 → involutionCount F 3 = 2) := by
  refine ⟨fun hp => ?_, fun hp => (involutionCount_char F q hcard hq 3 Nat.prime_three hp.symm).2⟩
  have hp' : 3 ≠ ringChar F := fun h => hp h.symm
  have hq3 : q % 3 ≠ 0 := fun h => hp ((ringChar_eq_iff_dvd_card Nat.prime_three).2
    (by rw [hcard]; omega))
  suffices (involutionCount F 3 : ℤ) = 2 * q by exact_mod_cast this
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h
  · obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
    rw [involutionCount_prime_dvd F q hcard hq 3 Nat.prime_three hp' k hk, hk]
    push_cast
    ring
  · have ho : 2 = orderOf (q : ZMod 3) := by
      rw [← ZMod.natCast_mod, h, eq_comm, orderOf_eq_iff (by norm_num)]
      decide
    rw [involutionCount_prime_not_dvd F q hcard hq 3 Nat.prime_three hp' (by omega) 2 ho 1
      (by norm_num)]
    ring

/-- **Corollary 2(3).** For odd `q`, `φ(4, q) = 4q - 2`. -/
theorem involutionCount_four_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 4 : ℤ) = 4 * (q : ℤ) - 2 := by
  classical
  subst hcard
  have hsum : ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ 4 - C (θ : F)) - 2) =
      ∑ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
        ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ 4 - C θ) - 2) :=
    CountTools.sum_units_eq_sum_ne_zero
      fun θ : F => (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ 4 - C θ) - 2
  rw [involutionCount_of_odd F _ rfl hq 4 (by norm_num), hsum]
  obtain ⟨j, hj⟩ := hq
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `q = 4k + 1`: `2 ^ r - 2 = 12 [θ ∈ 𝔽_q^×4] + 2 [θ ∈ 𝔽_q^×2]`.
    have hq4 : Fintype.card F = 4 * k + 1 := by omega
    have hpt : ∀ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
        (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ 4 - C θ) - 2 =
          12 * (if θ ^ k = 1 then 1 else 0) + 2 * (if θ ^ (2 * k) = 1 then 1 else 0) := by
      intro θ hθ
      rw [r4_of_card_eq_four_mul_add_one hq4 (Finset.mem_filter.1 hθ).2]
      by_cases h1 : θ ^ k = 1
      · have h2 : θ ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
        simp only [h1, h2, ↓reduceIte]
        norm_num
      · by_cases h2 : θ ^ (2 * k) = 1 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.filter_filter, Finset.filter_filter,
      card_pow_eq_one (d := 4) (by norm_num) (by omega),
      card_pow_eq_one (d := 2) (by norm_num) (by omega), hq4]
    push_cast
    ring
  · -- `q = 4k + 3`: `2 ^ r - 2 = 2 + 4 [θ ∈ 𝔽_q^×2]`.
    have hq4 : Fintype.card F = 4 * k + 3 := by omega
    have hpt : ∀ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
        (2 : ℤ) ^ numMonicIrreducibleFactors (X ^ 4 - C θ) - 2 =
          2 + 4 * (if θ ^ (2 * k + 1) = 1 then 1 else 0) := by
      intro θ hθ
      rw [r4_of_card_eq_four_mul_add_three hq4 (Finset.mem_filter.1 hθ).2]
      by_cases h1 : θ ^ (2 * k + 1) = 1 <;> simp [h1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.sum_boole, Finset.filter_filter, CountTools.card_ne_zero_eq F,
      card_pow_eq_one (d := 2) (by norm_num) (by omega), hq4, nsmul_eq_mul]
    push_cast
    ring

/-- **Corollary 2(4).** For odd `q`: `φ(5, q) = 6(q - 1) + 2` if
`q ≡ ±1 (mod 5)`, `φ(5, q) = 2(q - 1) + 2` if `q ≡ ±2 (mod 5)`, and
`φ(5, q) = 2` if `p = 5`. -/
theorem involutionCount_five_size (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) :
    ((q : ZMod 5) = 1 ∨ (q : ZMod 5) = -1 →
        (involutionCount F 5 : ℤ) = 6 * ((q : ℤ) - 1) + 2) ∧
      ((q : ZMod 5) = 2 ∨ (q : ZMod 5) = -2 →
        (involutionCount F 5 : ℤ) = 2 * ((q : ℤ) - 1) + 2) ∧
      (ringChar F = 5 → involutionCount F 5 = 2) := by
  have h5 : Nat.Prime 5 := Nat.prime_five
  have hp : ∀ c : ZMod 5, c ≠ 0 → (q : ZMod 5) = c → 5 ≠ ringChar F := fun c hc h h' =>
    hc (by rw [← h, ← hcard]; exact (ringChar_eq_iff_natCast_eq_zero h5).1 h'.symm)
  have hmod : ∀ c : ZMod 5, (q : ZMod 5) = c → q % 5 = c.val := fun c h => by
    rw [← h, ZMod.val_natCast]
  -- Theorem 2(c) with `o = ord_5(q)` and `4 = o s`.
  have hc : ∀ c : ZMod 5, (q : ZMod 5) = c → c ≠ 0 → ¬ (5 : ℤ) ∣ (q : ℤ) - 1 → ∀ o s : ℕ,
      orderOf c = o → 5 = o * s + 1 →
        (involutionCount F 5 : ℤ) = 2 + ((q : ℤ) - 1) * (2 ^ (1 + s) - 2) :=
    fun c h hc0 hd o s ho hs =>
      involutionCount_prime_not_dvd F q hcard hq 5 h5 (hp c hc0 h) hd o (by rw [h, ho]) s hs
  refine ⟨?_, ?_, fun h => (involutionCount_char F q hcard hq 5 h5 h.symm).2⟩
  · rintro (h | h)
    · have h' : q % 5 = 1 := hmod 1 h
      obtain ⟨k, hk⟩ : ∃ k, q = 5 * k + 1 := ⟨q / 5, by omega⟩
      rw [involutionCount_prime_dvd F q hcard hq 5 h5 (hp 1 (by decide) h) k hk, hk]
      push_cast
      ring
    · have h' : q % 5 = 4 := hmod (-1) h
      rw [hc (-1) h (by decide) (by omega) 2 2 (by rw [orderOf_eq_iff (by norm_num)]; decide)
        (by norm_num)]
      ring
  · rintro (h | h)
    · have h' : q % 5 = 2 := hmod 2 h
      rw [hc 2 h (by decide) (by omega) 4 1 (by rw [orderOf_eq_iff (by norm_num)]; decide)
        (by norm_num)]
      ring
    · have h' : q % 5 = 3 := hmod (-2) h
      rw [hc (-2) h (by decide) (by omega) 4 1 (by rw [orderOf_eq_iff (by norm_num)]; decide)
        (by norm_num)]
      ring

/-- **Corollary 2, breakdown at `n = 5`.** For every odd `q`, the extrapolated
expression `2 ^ (5 - 2) (q - 1) + 2 = 8(q - 1) + 2` is not `φ(5, q)`. -/
theorem involutionCount_five_ne_extrapolation (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) :
    (involutionCount F 5 : ℤ) ≠ 8 * ((q : ℤ) - 1) + 2 := by
  obtain ⟨h1, h2, h3⟩ := involutionCount_five_size F q hcard hq
  have hq1 : 1 < q := hcard ▸ Fintype.one_lt_card
  have key : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 := by decide
  rcases key (q : ZMod 5) with h | h | h | h | h
  · rw [h3 ((ringChar_eq_iff_natCast_eq_zero Nat.prime_five).2 (hcard ▸ h))]
    push_cast
    omega
  · rw [h1 (Or.inl h)]; omega
  · rw [h1 (Or.inr h)]; omega
  · rw [h2 (Or.inl h)]; omega
  · rw [h2 (Or.inr h)]; omega

end ToeplitzInvolutionCounts
