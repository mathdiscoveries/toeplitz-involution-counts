/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.LineClassification
public import ToeplitzInvolutionCounts.ShiftAlgebra

/-!
# Lemma 2(3) and the master decomposition

Cardinalities of `𝒰`, `ℒ`, `𝒞_θ`, of the Toeplitz matrices with Toeplitz square, and the
inclusion-exclusion count of Toeplitz solutions of a monic quadratic.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts.MasterCountAux

open LineClassification

/-! ### Inclusion-exclusion for sets meeting pairwise in a common core -/

/-- If every `A i` contains `S` and distinct `A i` meet inside `S`, then
`|⋃ A i| = |S| + ∑ (|A i| - |S|)`. -/
theorem card_biUnion_core {X ι : Type*} [DecidableEq X] [Fintype ι] [Nonempty ι]
    (A : ι → Finset X) (S : Finset X) (hS : ∀ i, S ⊆ A i)
    (hA : ∀ i j, i ≠ j → A i ∩ A j ⊆ S) :
    ((Finset.univ.biUnion A).card : ℤ) = S.card + ∑ i, (((A i).card : ℤ) - S.card) := by
  have hU : Finset.univ.biUnion A = S ∪ Finset.univ.biUnion (fun i => A i \ S) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx⟩
    · rintro (hx | ⟨i, hi, -⟩)
      · obtain ⟨i⟩ := ‹Nonempty ι›
        exact ⟨i, hS i hx⟩
      · exact ⟨i, hi⟩
  have hdisj : Disjoint S (Finset.univ.biUnion fun i => A i \ S) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact Finset.disjoint_sdiff
  have hpair : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A i \ S) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    exact (Finset.mem_sdiff.1 hxi).2
      (hA i j hij (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hxi).1, (Finset.mem_sdiff.1 hxj).1⟩))
  rw [hU, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_sdiff_of_subset (hS i), Nat.cast_sub (Finset.card_le_card (hS i))]

/-! ### The `q + 1` pieces -/

variable {F : Type*} [Field F]

/-- The pieces of the decomposition: `none ↦ 𝒰` and `some θ ↦ 𝒞_θ` (so `some 0 ↦ ℒ`). -/
def piece {n : ℕ} : Option F → Matrix (Fin n) (Fin n) F → Prop
  | none, T => IsUpperTriangularToeplitz T
  | some θ, T => IsThetaCirculant θ T

/-- `T` is a scalar matrix. -/
def IsScalar {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ c : F, T = Matrix.scalar (Fin n) c

theorem isToeplitz_of_piece {n : ℕ} {o : Option F} {T : Matrix (Fin n) (Fin n) F}
    (h : piece o T) : IsToeplitz T := by
  cases o with
  | none => exact h.1
  | some θ => exact h.1

theorem piece_scalar {n : ℕ} (o : Option F) (c : F) :
    piece o (Matrix.scalar (Fin n) c) := by
  cases o with
  | none => exact isUpper_scalar c
  | some θ => exact isCirc_scalar θ c

/-- Lemma 2(1) restated: for `n ≥ 2`, a Toeplitz `T` has Toeplitz square iff it lies in a piece. -/
theorem isToeplitz_sq_iff_piece {n : ℕ} (hn : 2 ≤ n) {T : Matrix (Fin n) (Fin n) F}
    (hT : IsToeplitz T) : IsToeplitz (T ^ 2) ↔ ∃ o : Option F, piece o T := by
  rw [isToeplitz_sq_iff n hn T hT]
  constructor
  · rintro (h | h | ⟨θ, -, h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some 0, (isThetaCirculant_zero_iff T).2 h⟩
    · exact ⟨some θ, h⟩
  · rintro ⟨_ | θ, h⟩
    · exact Or.inl h
    · by_cases hθ : θ = 0
      · subst hθ
        exact Or.inr (Or.inl ((isThetaCirculant_zero_iff T).1 h))
      · exact Or.inr (Or.inr ⟨θ, hθ, h⟩)

/-- Lemma 2(2) restated: two distinct pieces meet in the scalar matrices. -/
theorem isScalar_of_piece {n : ℕ} (hn : 2 ≤ n) {o o' : Option F} (hne : o ≠ o')
    {T : Matrix (Fin n) (Fin n) F} (h : piece o T) (h' : piece o' T) : IsScalar T := by
  have key : ∀ θ : F, IsUpperTriangularToeplitz T → IsThetaCirculant θ T → IsScalar T := by
    intro θ hU hC
    by_cases hθ : θ = 0
    · subst hθ
      exact (upper_and_lower_iff_scalar n hn T).1 ⟨hU, (isThetaCirculant_zero_iff T).1 hC⟩
    · exact (upper_and_circulant_iff_scalar n hn θ hθ T).1 ⟨hU, hC⟩
  have key' : ∀ θ θ' : F, θ ≠ θ' → IsThetaCirculant θ T → IsThetaCirculant θ' T →
      IsScalar T := by
    intro θ θ' hne hC hC'
    by_cases hθ : θ = 0
    · subst hθ
      exact (lower_and_circulant_iff_scalar n hn θ' (Ne.symm hne) T).1
        ⟨(isThetaCirculant_zero_iff T).1 hC, hC'⟩
    by_cases hθ' : θ' = 0
    · subst hθ'
      exact (lower_and_circulant_iff_scalar n hn θ hθ T).1
        ⟨(isThetaCirculant_zero_iff T).1 hC', hC⟩
    exact (circulant_and_circulant_iff_scalar n hn θ θ' hθ hθ' hne T).1 ⟨hC, hC'⟩
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hne
    | some θ' => exact key θ' h h'
  | some θ =>
    cases o' with
    | none => exact key θ h' h
    | some θ' => exact key' θ θ' (fun e => hne (congrArg some e)) h h'

open Classical in
/-- The master inclusion-exclusion over the pieces, inside any set `Sol` of matrices. -/
theorem card_pieces {n : ℕ} (hn : 2 ≤ n) [Fintype F] (Sol : Finset (Matrix (Fin n) (Fin n) F)) :
    ((Sol.filter fun T => ∃ o : Option F, piece o T).card : ℤ) =
      (Sol.filter IsScalar).card +
        ∑ o : Option F, (((Sol.filter (piece o)).card : ℤ) - (Sol.filter IsScalar).card) := by
  have h : (Sol.filter fun T => ∃ o : Option F, piece o T) =
      Finset.univ.biUnion fun o => Sol.filter (piece o) := by
    ext T
    simp
  rw [h]
  apply card_biUnion_core
  · intro o T hT
    rw [Finset.mem_filter] at hT ⊢
    obtain ⟨hT, ⟨c, rfl⟩⟩ := hT
    exact ⟨hT, piece_scalar o c⟩
  · intro o o' hne T hT
    simp only [Finset.mem_inter, Finset.mem_filter] at hT ⊢
    exact ⟨hT.1.1, isScalar_of_piece hn hne hT.1.2 hT.2.2⟩

/-! ### Sizes of the pieces and of their solution sets -/

/-- `g(Tᵀ) = g(T)ᵀ`. -/
theorem aeval_transpose {n : ℕ} (T : Matrix (Fin n) (Fin n) F) (p : F[X]) :
    aeval T.transpose p = (aeval T p).transpose := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul, Matrix.transpose_pow]

open Classical in
/-- Inside a transposition-invariant set, transposition matches the members of `ℒ = 𝒞_0`
with the members of `𝒰`. -/
theorem card_upper_eq_card_lower [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    (Sol : Finset (Matrix (Fin n) (Fin n) F)) (hSol : ∀ T, T.transpose ∈ Sol ↔ T ∈ Sol) :
    (Sol.filter fun T => IsUpperTriangularToeplitz T).card =
      (Sol.filter fun T => IsThetaCirculant 0 T).card := by
  have hLU := (transpose_lower_upper (F := F) n hn).1
  symm
  refine Finset.card_nbij Matrix.transpose (fun T hT => ?_) (fun T _ U _ h => ?_)
    (fun U hU => ?_)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨(hSol T).2 hT.1, (hLU T).1 ((isThetaCirculant_zero_iff T).1 hT.2)⟩
  · exact Matrix.transpose_injective h
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hU
    refine ⟨U.transpose, ?_, Matrix.transpose_transpose U⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨(hSol _).2 hU.1,
      (isThetaCirculant_zero_iff _).2 ((hLU _).2 ?_)⟩
    rw [Matrix.transpose_transpose]
    exact hU.2

open Classical in
/-- `|𝒞_θ| = q ^ n` (any `θ`, `n ≥ 1`). -/
theorem card_circ [Fintype F] {n : ℕ} (hn : 1 ≤ n) (θ : F) :
    (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsThetaCirculant θ T).card =
      Fintype.card F ^ n := by
  have hB := bijOn_aeval_shiftMatrix n hn θ
  rw [show Fintype.card F ^ n = (Finset.univ : Finset (Fin n → F)).card by simp]
  symm
  refine Finset.card_nbij _ (fun c _ => ?_) (hB.injOn.mono (Set.subset_univ _)) (fun T hT => ?_)
  · simpa using hB.mapsTo (Set.mem_univ c)
  · obtain ⟨c, -, hc⟩ := hB.surjOn (by simpa using hT)
    exact ⟨c, by simp, hc⟩

open Classical in
/-- The solutions of `Q(T) = 0` in `𝒞_θ` correspond to the solutions of `Q(g) = 0` in
`F[X] ⧸ (X ^ n - θ)`. -/
theorem card_circ_sol [Fintype F] {n : ℕ} (hn : 1 ≤ n) (θ : F) (Q : F[X]) :
    ((Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => aeval T Q = 0).filter
        fun T => IsThetaCirculant θ T).card = polySolCount F n (X ^ n - C θ) Q := by
  have hB := bijOn_aeval_shiftMatrix n hn θ
  have hQ : ∀ c : Fin n → F, aeval (aeval (shiftMatrix n θ) (polyOfCoeffs n c)) Q = 0 ↔
      (X ^ n - C θ) ∣ Q.comp (polyOfCoeffs n c) := by
    intro c
    rw [← aeval_comp, aeval_shiftMatrix_eq_zero_iff n hn]
  unfold polySolCount
  symm
  refine Finset.card_nbij _ (fun c hc => ?_) (hB.injOn.mono (Set.subset_univ _))
    (fun T hT => ?_)
  · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hc ⊢
    exact ⟨(hQ c).2 hc, by simpa using hB.mapsTo (Set.mem_univ c)⟩
  · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hT
    obtain ⟨c, -, rfl⟩ := hB.surjOn (by simpa using hT.2)
    refine ⟨c, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (hQ c).1 hT.1

open Classical in
/-- The scalar members of `Sol` correspond to the `c ∈ F` with `c • 1 ∈ Sol`. -/
theorem card_scalar [Fintype F] {n : ℕ} (hn : 1 ≤ n) (Sol : Finset (Matrix (Fin n) (Fin n) F)) :
    (Sol.filter IsScalar).card =
      (Finset.univ.filter fun c : F => Matrix.scalar (Fin n) c ∈ Sol).card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  symm
  refine Finset.card_nbij (Matrix.scalar (Fin n)) (fun c hc => ?_)
    (fun c _ d _ h => Matrix.scalar_inj.1 h) (fun T hT => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    exact ⟨hc, c, rfl⟩
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hT
    obtain ⟨h, c, rfl⟩ := hT
    refine ⟨c, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact h

/-! ### Quadratic equations -/

/-- `1` is Toeplitz. -/
theorem isToeplitz_one (n : ℕ) : IsToeplitz (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j k l h
  simp only [Matrix.one_apply]
  have : (i = j) ↔ (k = l) := by
    rw [Fin.ext_iff, Fin.ext_iff]; omega
  by_cases hij : i = j
  · simp [hij, this.1 hij]
  · have hkl : ¬ k = l := fun h' => hij (this.2 h')
    simp [hij, hkl]

/-- A Toeplitz root of `X ^ 2 - a X - b` has Toeplitz square `a T + b`. -/
theorem isToeplitz_sq_of_aeval {n : ℕ} {T : Matrix (Fin n) (Fin n) F} (hT : IsToeplitz T)
    (a b : F) (h : aeval T (X ^ 2 - C a * X - C b) = 0) : IsToeplitz (T ^ 2) := by
  have hsq : T ^ 2 = a • T + b • (1 : Matrix (Fin n) (Fin n) F) := by
    rw [← sub_eq_zero, ← sub_sub, ← h]
    simp [Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
  rw [hsq]
  intro i j k l e
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hT i j k l e, isToeplitz_one n i j k l e]

/-- `g(c • 1) = g(c) • 1`, so `g(c • 1) = 0` iff `g(c) = 0` (`n ≥ 1`). -/
theorem aeval_scalar_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (c : F) (p : F[X]) :
    aeval (Matrix.scalar (Fin n) c) p = 0 ↔ p.eval c = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hs : ∀ x : F, Matrix.scalar (Fin n) x = algebraMap F (Matrix (Fin n) (Fin n) F) x := by
    intro x
    rw [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    rfl
  rw [hs, aeval_algebraMap_apply_eq_algebraMap_eval, ← hs, ← (Matrix.scalar (Fin n)).map_zero,
    Matrix.scalar_inj]

end ToeplitzInvolutionCounts.MasterCountAux

namespace ToeplitzInvolutionCounts

open MasterCountAux

open Classical in
/-- **Lemma 2(3), first half.** Over `𝔽_q` and for `n ≥ 2`, each of the
`q + 1` subspaces `𝒰`, `ℒ`, `𝒞_θ` (`θ ≠ 0`) has `q ^ n` elements. -/
theorem card_upper_lower_circulant (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsUpperTriangularToeplitz T).card = q ^ n ∧
      (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsLowerTriangularToeplitz T).card = q ^ n ∧
      ∀ θ : F, θ ≠ 0 →
        (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
          IsThetaCirculant θ T).card = q ^ n := by
  have hn1 : 1 ≤ n := by omega
  subst hcard
  refine ⟨?_, ?_, fun θ _ => card_circ hn1 θ⟩
  · rw [card_upper_eq_card_lower hn1 Finset.univ (by simp), card_circ hn1]
  · rw [Finset.filter_congr fun T _ => (isThetaCirculant_zero_iff T).symm, card_circ hn1]

open Classical in
/-- **Lemma 2(3), second half.** Over `𝔽_q` and for `n ≥ 2`, the number of
Toeplitz `T` with Toeplitz square is `q + (q + 1)(q ^ n - q)`. -/
theorem card_toeplitz_sq_toeplitz (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ IsToeplitz (T ^ 2)).card : ℤ) =
      (q : ℤ) + ((q : ℤ) + 1) * ((q : ℤ) ^ n - (q : ℤ)) := by
  have hn1 : 1 ≤ n := by omega
  subst hcard
  have e0 : (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
      IsToeplitz T ∧ IsToeplitz (T ^ 2)) =
        Finset.univ.filter fun T => ∃ o : Option F, piece o T := by
    refine Finset.filter_congr fun T _ => ⟨fun ⟨hT, h2⟩ => (isToeplitz_sq_iff_piece hn hT).1 h2,
      fun ⟨o, ho⟩ => ?_⟩
    have hT := isToeplitz_of_piece ho
    exact ⟨hT, (isToeplitz_sq_iff_piece hn hT).2 ⟨o, ho⟩⟩
  have hS : (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => IsScalar T).card =
      Fintype.card F := by
    rw [card_scalar hn1]
    simp
  have hP : ∀ o : Option F, (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
      piece o T).card = Fintype.card F ^ n := by
    rintro (_ | θ)
    · exact (card_upper_eq_card_lower hn1 Finset.univ (by simp)).trans (card_circ hn1 0)
    · exact card_circ hn1 θ
  rw [e0, card_pieces hn]
  simp only [hS, hP, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
  push_cast
  ring

open Classical in
/-- **Master decomposition (1) of the report.** For `n ≥ 2` and a monic quadratic
`Q = X ^ 2 - a X - b`, the Toeplitz solutions of `Q(T) = 0` number
`s + 2 (N_0 - s) + ∑_{θ ≠ 0} (N_θ - s)`, where `s` counts the roots of `Q` in `F`
and `N_θ = polySolCount F n (X ^ n - C θ) Q` counts the solutions in
`F[X] ⧸ (X ^ n - θ)`. -/
theorem card_toeplitz_aeval_quadratic (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n)
    (a b : F) (Q : F[X]) (hQ : Q = X ^ 2 - C a * X - C b) :
    ((Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
        IsToeplitz T ∧ aeval T Q = 0).card : ℤ) =
      ((Finset.univ.filter fun c : F => Q.eval c = 0).card : ℤ) +
        2 * ((polySolCount F n (X ^ n) Q : ℤ) -
          (Finset.univ.filter fun c : F => Q.eval c = 0).card) +
        ∑ θ ∈ Finset.univ.filter (fun θ : F => θ ≠ 0),
          ((polySolCount F n (X ^ n - C θ) Q : ℤ) -
            (Finset.univ.filter fun c : F => Q.eval c = 0).card) := by
  have hn1 : 1 ≤ n := by omega
  set Sol := Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F => aeval T Q = 0 with hSol
  have e0 : (Finset.univ.filter fun T : Matrix (Fin n) (Fin n) F =>
      IsToeplitz T ∧ aeval T Q = 0) = Sol.filter fun T => ∃ o : Option F, piece o T := by
    ext T
    simp only [hSol, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hT, h⟩
      exact ⟨h, (isToeplitz_sq_iff_piece hn hT).1 (isToeplitz_sq_of_aeval hT a b (hQ ▸ h))⟩
    · rintro ⟨h, o, ho⟩
      exact ⟨isToeplitz_of_piece ho, h⟩
  have hS : (Sol.filter IsScalar).card = (Finset.univ.filter fun c : F => Q.eval c = 0).card := by
    rw [card_scalar hn1]
    congr 1
    ext c
    simp only [hSol, Finset.mem_filter, Finset.mem_univ, true_and]
    exact aeval_scalar_eq_zero_iff hn1 c Q
  have hU : (Sol.filter (piece none)).card = polySolCount F n (X ^ n) Q := by
    have := (card_upper_eq_card_lower hn1 Sol (fun T => by
      simp only [hSol, Finset.mem_filter, Finset.mem_univ, true_and, aeval_transpose,
        Matrix.transpose_eq_zero])).trans (card_circ_sol hn1 0 Q)
    rwa [C_0, sub_zero] at this
  have hC : ∀ θ : F, (Sol.filter (piece (some θ))).card = polySolCount F n (X ^ n - C θ) Q :=
    fun θ => card_circ_sol hn1 θ Q
  have e1 : Finset.univ.filter (fun θ : F => θ ≠ 0) = Finset.univ.erase 0 := by
    ext θ
    simp
  rw [e0, card_pieces hn, Fintype.sum_option, hS, hU, e1]
  simp only [hC]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), C_0, sub_zero]
  ring

end ToeplitzInvolutionCounts
