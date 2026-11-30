/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Coefficient vectors and polynomial solution counts

Shared helpers for the counting modules. A vector `c : Fin n → F` stands for
the polynomial `∑ i, c i X ^ i` of degree `< n`; `polySolCount F n f Q` counts
the vectors `c` for which `f ∣ Q ∘ (∑ i, c i X ^ i)`. Over the residue system
of degree `< n` polynomials modulo a monic `f` of degree `n`, this is the number
of solutions of `Q(g) = 0` in `F[X] ⧸ (f)`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

/-- The polynomial `∑_{i < n} c i X ^ i` of a coefficient vector. -/
noncomputable def polyOfCoeffs {R : Type*} [Semiring R] (n : ℕ) (c : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

open Classical in
/-- The number of coefficient vectors `c : Fin n → F` with `f ∣ Q.comp (polyOfCoeffs n c)`. -/
noncomputable def polySolCount (F : Type*) [Field F] [Fintype F] (n : ℕ) (f Q : F[X]) : ℕ :=
  (Finset.univ.filter fun c : Fin n → F => f ∣ Q.comp (polyOfCoeffs n c)).card

section Basic

variable {R : Type*} [Semiring R]

theorem coeff_polyOfCoeffs (n : ℕ) (c : Fin n → R) (k : ℕ) :
    (polyOfCoeffs n c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  unfold polyOfCoeffs
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have : k ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : k ≠ (b : ℕ) := fun e => h (e ▸ b.2)
    simp [this]

theorem coeff_polyOfCoeffs_fin (n : ℕ) (c : Fin n → R) (i : Fin n) :
    (polyOfCoeffs n c).coeff i = c i := by
  rw [coeff_polyOfCoeffs]; simp

theorem degree_polyOfCoeffs_lt (n : ℕ) (c : Fin n → R) : (polyOfCoeffs n c).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOfCoeffs]; simp [show ¬ m < n by omega]

theorem polyOfCoeffs_injective (n : ℕ) : Function.Injective (polyOfCoeffs (R := R) n) := by
  intro c d h
  funext i
  rw [← coeff_polyOfCoeffs_fin n c i, ← coeff_polyOfCoeffs_fin n d i, h]

/-- Every polynomial of degree `< n` is `polyOfCoeffs n` of its coefficient vector. -/
theorem polyOfCoeffs_coeff_of_degree_lt (n : ℕ) (g : R[X]) (hg : g.degree < n) :
    polyOfCoeffs n (fun i : Fin n => g.coeff i) = g := by
  ext k
  rw [coeff_polyOfCoeffs]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hg (by exact_mod_cast not_lt.mp h))).symm

theorem exists_polyOfCoeffs_eq (n : ℕ) (g : R[X]) (hg : g.degree < n) :
    ∃ c : Fin n → R, polyOfCoeffs n c = g :=
  ⟨_, polyOfCoeffs_coeff_of_degree_lt n g hg⟩

theorem polyOfCoeffs_zero (n : ℕ) : polyOfCoeffs n (0 : Fin n → R) = 0 := by
  simp [polyOfCoeffs]

end Basic

end ToeplitzInvolutionCounts
