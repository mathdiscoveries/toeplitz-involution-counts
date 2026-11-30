/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul

/-!
# Definition 1 and Lemma 1 (Toeplitz product criterion)

The two equivalent forms of "Toeplitz" and the product criterion.

`isToeplitz_iff_exists_coeff` carries `[Nonempty R]` (without it the
statement fails at `R = Empty`, `n = 0`: `not_forall_isToeplitz_iff_exists_coeff`).

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

namespace ProductCriterion

/-- Every matrix of the form `toeplitzMatrix n c` is Toeplitz. -/
theorem isToeplitz_toeplitzMatrix {R : Type*} (n : ℕ) (c : ℤ → R) :
    IsToeplitz (toeplitzMatrix n c) := by
  intro i j k l h
  simp only [toeplitzMatrix, Matrix.of_apply]
  congr 1
  omega

/-- The diagonal sequence read off a matrix: `c d = T d⁺ d⁻`, with a default
value outside `|d| < n`. -/
noncomputable def coeffOf {R : Type*} [Nonempty R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (d : ℤ) : R :=
  if h : d.toNat < n ∧ (-d).toNat < n then T ⟨d.toNat, h.1⟩ ⟨(-d).toNat, h.2⟩
  else Classical.arbitrary R

theorem eq_toeplitzMatrix_coeffOf {R : Type*} [Nonempty R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (hT : IsToeplitz T) :
    T = toeplitzMatrix n (coeffOf T) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have h : ((i : ℤ) - j).toNat < n ∧ (-((i : ℤ) - j)).toNat < n := by omega
  simp only [toeplitzMatrix, Matrix.of_apply, coeffOf, h.1, h.2, and_self, ↓reduceDIte]
  apply hT
  simp only
  omega

/-- Shifting both indices by `t` along a diagonal. -/
theorem shift_add {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    (hS : ∀ (i j : Fin n) (hi : (i : ℕ) + 1 < n) (hj : (j : ℕ) + 1 < n),
        T ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) + 1, hj⟩ = T i j) :
    ∀ (t : ℕ) (i j : Fin n) (hi : (i : ℕ) + t < n) (hj : (j : ℕ) + t < n),
      T ⟨(i : ℕ) + t, hi⟩ ⟨(j : ℕ) + t, hj⟩ = T i j := by
  intro t
  induction t with
  | zero => intro i j _ _; rfl
  | succ t ih =>
    intro i j hi hj
    have h1 := hS ⟨(i : ℕ) + t, by omega⟩ ⟨(j : ℕ) + t, by omega⟩ (by simp; omega)
      (by simp; omega)
    simp only at h1
    rw [← ih i j (by omega) (by omega), ← h1]
    rfl

end ProductCriterion

open ProductCriterion

/-- Definition 1, first form, for a nonempty coefficient type (without `Nonempty R` the
statement fails at `R = Empty`, `n = 0`; see `not_forall_isToeplitz_iff_exists_coeff`). -/
theorem isToeplitz_iff_exists_coeff_of_nonempty {R : Type*} [Nonempty R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) :
    IsToeplitz T ↔ ∃ c : ℤ → R, T = toeplitzMatrix n c := by
  constructor
  · intro hT
    exact ⟨coeffOf T, eq_toeplitzMatrix_coeffOf T hT⟩
  · rintro ⟨c, rfl⟩
    exact isToeplitz_toeplitzMatrix n c

theorem isToeplitz_iff_exists_coeff_of_pos {R : Type*} {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin n) (Fin n) R) :
    IsToeplitz T ↔ ∃ c : ℤ → R, T = toeplitzMatrix n c := by
  have : Nonempty R := ⟨T ⟨0, hn⟩ ⟨0, hn⟩⟩
  exact isToeplitz_iff_exists_coeff_of_nonempty T

/-- Definition 1, first form: over any nonempty type `R`, `T` is Toeplitz iff
`T i j = c (i - j)` for some diagonal sequence `c`. -/
theorem isToeplitz_iff_exists_coeff {R : Type*} [Nonempty R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) :
    IsToeplitz T ↔ ∃ c : ℤ → R, T = toeplitzMatrix n c :=
  isToeplitz_iff_exists_coeff_of_nonempty T

/-- Without `Nonempty R`, the first form fails at `R = Empty`, `n = 0`. -/
theorem not_forall_isToeplitz_iff_exists_coeff :
    ¬ ∀ {R : Type} {n : ℕ} (T : Matrix (Fin n) (Fin n) R),
      IsToeplitz T ↔ ∃ c : ℤ → R, T = toeplitzMatrix n c := by
  intro h
  obtain ⟨c, -⟩ := (h (R := Empty) (n := 0) (fun i => i.elim0)).1 (fun i => i.elim0)
  exact (c 0).elim

/-- Definition 1, second form: `T` is Toeplitz iff `T (i+1) (j+1) = T i j`
for all `0 ≤ i, j ≤ n - 2`. -/
theorem isToeplitz_iff_shift {R : Type*} {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) :
    IsToeplitz T ↔
      ∀ (i j : Fin n) (hi : (i : ℕ) + 1 < n) (hj : (j : ℕ) + 1 < n),
        T ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) + 1, hj⟩ = T i j := by
  constructor
  · intro hT i j hi hj
    apply hT
    simp only
    omega
  · intro hS i j k l h
    rcases le_total (k : ℕ) (i : ℕ) with hki | hik
    · have h1 := shift_add T hS ((i : ℕ) - k) k l (by omega) (by omega)
      rw [← h1]
      congr 1 <;> ext <;> simp <;> omega
    · have h1 := shift_add T hS ((k : ℕ) - i) i j (by omega) (by omega)
      rw [← h1]
      congr 1 <;> ext <;> simp <;> omega

namespace ProductCriterion

/-- The `(i, j)` entry of a product of two Toeplitz matrices, as a sum over
`range n`. -/
theorem mul_apply_eq_sum {R : Type*} [CommRing R] (n : ℕ) (α β : ℤ → R)
    (i j : Fin n) :
    (toeplitzMatrix n α * toeplitzMatrix n β) i j =
      ∑ k ∈ Finset.range n, α ((i : ℤ) - (k : ℤ)) * β ((k : ℤ) - (j : ℤ)) := by
  simp only [Matrix.mul_apply, toeplitzMatrix, Matrix.of_apply]
  exact Fin.sum_univ_eq_sum_range (fun k => α ((i : ℤ) - (k : ℤ)) * β ((k : ℤ) - (j : ℤ))) n

/-- The difference of consecutive entries along a diagonal of a product of
two Toeplitz matrices of size `m + 1`: only the first term of the shifted sum
and the last term of the unshifted sum survive. -/
theorem sum_shift {R : Type*} [CommRing R] (m : ℕ) (α β : ℤ → R) (i j : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        α (((i + 1 : ℕ) : ℤ) - (k : ℤ)) * β ((k : ℤ) - ((j + 1 : ℕ) : ℤ))) =
      (∑ k ∈ Finset.range m, α ((i : ℤ) - (k : ℤ)) * β ((k : ℤ) - (j : ℤ))) +
        α ((i : ℤ) + 1) * β (-((j : ℤ) + 1)) ∧
    (∑ k ∈ Finset.range (m + 1), α ((i : ℤ) - (k : ℤ)) * β ((k : ℤ) - (j : ℤ))) =
      (∑ k ∈ Finset.range m, α ((i : ℤ) - (k : ℤ)) * β ((k : ℤ) - (j : ℤ))) +
        α ((i : ℤ) - m) * β ((m : ℤ) - j) := by
  constructor
  · rw [Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      push_cast
      congr 2 <;> ring
  · rw [Finset.sum_range_succ]

end ProductCriterion

/-- **Lemma 1.** Over a commutative ring `R`, for `n ≥ 1` and Toeplitz
`A = (α_{i-j})`, `B = (β_{i-j})`: `A * B` is Toeplitz iff
`α_i β_{-j} = α_{i-n} β_{n-j}` for all `1 ≤ i, j ≤ n - 1`. -/
theorem toeplitz_mul_isToeplitz_iff {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (α β : ℤ → R) :
    IsToeplitz (toeplitzMatrix n α * toeplitzMatrix n β) ↔
      ∀ i j : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 1 → 1 ≤ j → j ≤ (n : ℤ) - 1 →
        α i * β (-j) = α (i - (n : ℤ)) * β ((n : ℤ) - j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the shift step at `(i, j)` is exactly the criterion at `(i + 1, j + 1)`
  have key : ∀ (i j : Fin (m + 1)) (hi : (i : ℕ) + 1 < m + 1) (hj : (j : ℕ) + 1 < m + 1),
      ((toeplitzMatrix (m + 1) α * toeplitzMatrix (m + 1) β) ⟨(i : ℕ) + 1, hi⟩
          ⟨(j : ℕ) + 1, hj⟩ =
        (toeplitzMatrix (m + 1) α * toeplitzMatrix (m + 1) β) i j ↔
      α ((i : ℤ) + 1) * β (-((j : ℤ) + 1)) =
        α (((i : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)) *
          β (((m + 1 : ℕ) : ℤ) - ((j : ℤ) + 1))) := by
    intro i j hi hj
    rw [mul_apply_eq_sum, mul_apply_eq_sum]
    obtain ⟨h1, h2⟩ := sum_shift m α β (i : ℕ) (j : ℕ)
    simp only at h1 ⊢
    rw [h1, h2, add_right_inj]
    have e1 : (i : ℤ) - (m : ℤ) = ((i : ℤ) + 1) - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (m : ℤ) - (j : ℤ) = ((m + 1 : ℕ) : ℤ) - ((j : ℤ) + 1) := by push_cast; ring
    rw [e1, e2]
  rw [isToeplitz_iff_shift]
  constructor
  · intro h I J hI1 hI2 hJ1 hJ2
    lift I to ℕ using (by omega)
    lift J to ℕ using (by omega)
    obtain ⟨i, rfl⟩ : ∃ i, I = i + 1 := ⟨I - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    have := (key ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega) (by simp; omega)).1
      (h _ _ _ _)
    push_cast
    simpa using this
  · intro h i j hi hj
    refine (key i j hi hj).2 ?_
    exact h _ _ (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)

end ToeplitzInvolutionCounts
