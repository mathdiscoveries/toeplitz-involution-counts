/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.PolyCoeffs

/-!
# Lemma 3 (polynomial algebra isomorphisms)

`g ↦ g(Z_θ)` identifies `F[X] ⧸ (X ^ n - θ)` with `𝒞_θ`; transposition swaps `ℒ` and `𝒰`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts.ShiftAlgebraAux

variable {F : Type*} [Field F]

/-- Left multiplication by `Z_θ` shifts rows down, wrapping row `n - 1` to row `0` with `θ`. -/
theorem shiftMatrix_mul_apply (n : ℕ) (θ : F) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (shiftMatrix n θ * M) i j =
      if h : (i : ℕ) = 0 then θ * M ⟨n - 1, by omega⟩ j else M ⟨(i : ℕ) - 1, by omega⟩ j := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp [shiftMatrix, h]
      omega
    · intro k _ hk
      have : (k : ℕ) + 1 ≠ n := fun e => hk (Fin.ext (by simp; omega))
      simp [shiftMatrix, h, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp [shiftMatrix, h]
      omega
    · intro k _ hk
      have : (i : ℕ) ≠ k + 1 := fun e => hk (Fin.ext (by simp; omega))
      simp [shiftMatrix, h, this]
    · simp

/-- `(Z_θ ^ d) i j` for `d ≤ n`: `1` on the `d`-th subdiagonal, `θ` on the `(n - d)`-th
superdiagonal. -/
theorem shiftMatrix_pow_apply (n : ℕ) (θ : F) (d : ℕ) (hd : d ≤ n) (i j : Fin n) :
    (shiftMatrix n θ ^ d) i j =
      if (i : ℕ) = j + d then 1 else if (i : ℕ) + n = j + d then θ else 0 := by
  induction d generalizing i j with
  | zero =>
    have := j.isLt
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [pow_succ', shiftMatrix_mul_apply]
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0, ih (by omega)]
      rw [ite_eq_right (show ¬ n - 1 + n = (j : ℕ) + d by omega),
        ite_eq_right (show ¬ (i : ℕ) = j + (d + 1) by omega)]
      by_cases h1 : n - 1 = (j : ℕ) + d
      · rw [ite_eq_left h1, ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
    · rw [dite_eq_right h0, ih (by omega)]
      simp only [show (i : ℕ) - 1 + n = j + d ↔ (i : ℕ) + n = j + (d + 1) by omega,
        show (i : ℕ) - 1 = j + d ↔ (i : ℕ) = j + (d + 1) by omega]

/-- The `θ`-circulant matrix with first column `c`. -/
def circMat (n : ℕ) (θ : F) (c : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if h : (j : ℕ) ≤ i then c ⟨(i : ℕ) - j, by omega⟩ else θ * c ⟨(i : ℕ) + n - j, by omega⟩

/-- Column `0` of a matrix (the index `0` exists as soon as some row index does). -/
def colZero {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : Fin n → F :=
  fun i => T i ⟨0, by have := i.isLt; omega⟩

/-- `(∑ cᵢ Xⁱ)(Z_θ)` is the `θ`-circulant with first column `c`. -/
theorem aeval_polyOfCoeffs (n : ℕ) (θ : F) (c : Fin n → F) :
    aeval (shiftMatrix n θ) (polyOfCoeffs n c) = circMat n θ c := by
  ext i j
  have hterm : ∀ k : Fin n, aeval (shiftMatrix n θ) (C (c k) * X ^ (k : ℕ)) i j =
      c k * if (i : ℕ) = j + k then 1 else if (i : ℕ) + n = j + k then θ else 0 := by
    intro k
    rw [map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
      shiftMatrix_pow_apply n θ k k.isLt.le]
  rw [polyOfCoeffs, map_sum, Matrix.sum_apply, Finset.sum_congr rfl fun k _ => hterm k]
  simp only [circMat, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : (j : ℕ) ≤ i
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single ⟨(i : ℕ) - j, by omega⟩]
    · rw [ite_eq_left (by simp only; omega), mul_one]
    · intro k _ hk
      have h1 : ¬ (i : ℕ) = j + k := fun e => hk (Fin.ext (by simp only; omega))
      have h2 : ¬ (i : ℕ) + n = j + k := by have := k.isLt; omega
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · simp
  · rw [dite_eq_right h]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + n - j, by omega⟩]
    · rw [ite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega), mul_comm]
    · intro k _ hk
      have h1 : ¬ (i : ℕ) = j + k := by omega
      have h2 : ¬ (i : ℕ) + n = j + k := fun e => hk (Fin.ext (by simp only; omega))
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · simp

/-- `circMat n θ c` lies in `𝒞_θ`. -/
theorem circMat_isThetaCirculant (n : ℕ) (θ : F) (c : Fin n → F) :
    IsThetaCirculant θ (circMat n θ c) := by
  constructor
  · intro i j k l h
    simp only [circMat, Matrix.of_apply]
    by_cases hji : (j : ℕ) ≤ i
    · rw [dite_eq_left hji, dite_eq_left (by omega)]
      congr 2
      omega
    · rw [dite_eq_right hji, dite_eq_right (by omega)]
      congr 3
      omega
  · intro i j k l h
    have := j.isLt
    have := k.isLt
    simp only [circMat, Matrix.of_apply]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 3
    omega

/-- The first column of `circMat n θ c` is `c`. -/
theorem circMat_colZero (n : ℕ) (θ : F) (c : Fin n → F) : colZero (circMat n θ c) = c := by
  funext i
  simp only [colZero, circMat, Matrix.of_apply]
  rw [dite_eq_left (Nat.zero_le _)]
  simp

/-- A `θ`-circulant is determined by its first column. -/
theorem eq_circMat {n : ℕ} {θ : F} {T : Matrix (Fin n) (Fin n) F}
    (hT : IsThetaCirculant θ T) : T = circMat n θ (colZero T) := by
  ext i j
  simp only [circMat, Matrix.of_apply, colZero]
  split_ifs with h
  · exact hT.1 _ _ _ _ (by simp only; omega)
  · exact hT.2 _ _ _ _ (by simp only; omega)

/-- `Z_θ ^ n = θ • 1`. -/
theorem aeval_X_pow_sub_C (n : ℕ) (θ : F) :
    aeval (shiftMatrix n θ) (X ^ n - C θ) = 0 := by
  ext i j
  rw [map_sub, map_pow, aeval_X, aeval_C, Matrix.sub_apply,
    shiftMatrix_pow_apply n θ n le_rfl, Matrix.algebraMap_matrix_apply]
  have := i.isLt
  rw [ite_eq_right (by omega)]
  simp only [add_left_inj, Fin.val_inj, Matrix.zero_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  split_ifs <;> simp

/-- `g(Z_θ)` only depends on `g` modulo `X ^ n - θ`. -/
theorem aeval_modByMonic (n : ℕ) (θ : F) (g : F[X]) :
    aeval (shiftMatrix n θ) (g %ₘ (X ^ n - C θ)) = aeval (shiftMatrix n θ) g := by
  conv_rhs => rw [← modByMonic_add_div g (X ^ n - C θ)]
  rw [map_add, map_mul, aeval_X_pow_sub_C, zero_mul, add_zero]

/-- The remainder modulo `X ^ n - θ` has degree `< n`. -/
theorem eq_polyOfCoeffs_modByMonic (n : ℕ) (hn : 1 ≤ n) (θ : F) (g : F[X]) :
    polyOfCoeffs n (fun i : Fin n => (g %ₘ (X ^ n - C θ)).coeff i) = g %ₘ (X ^ n - C θ) := by
  apply polyOfCoeffs_coeff_of_degree_lt
  have := degree_modByMonic_lt g (monic_X_pow_sub_C θ (by omega : n ≠ 0))
  rwa [degree_X_pow_sub_C (by omega)] at this

/-- `g(Z_θ)` is the `θ`-circulant of the coefficients of `g mod (X ^ n - θ)`. -/
theorem aeval_eq_circMat (n : ℕ) (hn : 1 ≤ n) (θ : F) (g : F[X]) :
    aeval (shiftMatrix n θ) g =
      circMat n θ (fun i : Fin n => (g %ₘ (X ^ n - C θ)).coeff i) := by
  rw [← aeval_modByMonic n θ g]
  conv_lhs => rw [← eq_polyOfCoeffs_modByMonic n hn θ g]
  rw [aeval_polyOfCoeffs]

/-- The kernel of `g ↦ g(Z_θ)`: read the first column of the remainder. -/
theorem aeval_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) (θ : F) (g : F[X]) :
    aeval (shiftMatrix n θ) g = 0 ↔ (X ^ n - C θ) ∣ g := by
  constructor
  · intro h
    rw [← modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C θ (by omega : n ≠ 0)),
      ← eq_polyOfCoeffs_modByMonic n hn]
    rw [aeval_eq_circMat n hn] at h
    have h0 := congrArg colZero h
    rw [circMat_colZero] at h0
    rw [h0]
    exact polyOfCoeffs_zero n
  · rintro ⟨u, rfl⟩
    rw [map_mul, aeval_X_pow_sub_C, zero_mul]

/-- `ℒ ⊆ 𝒞_0`. -/
theorem isThetaCirculant_zero_of_lower {n : ℕ} {T : Matrix (Fin n) (Fin n) F}
    (hT : IsLowerTriangularToeplitz T) : IsThetaCirculant 0 T := by
  refine ⟨hT.1, fun i j k l h => ?_⟩
  have := k.isLt
  rw [zero_mul]
  exact hT.2 i j (by omega)

/-- Lower triangular Toeplitz matrices commute (both are polynomials in `Z_0`). -/
theorem lower_commute (n : ℕ) {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsLowerTriangularToeplitz A) (hB : IsLowerTriangularToeplitz B) : A * B = B * A := by
  rw [eq_circMat (isThetaCirculant_zero_of_lower hA),
    eq_circMat (isThetaCirculant_zero_of_lower hB), ← aeval_polyOfCoeffs, ← aeval_polyOfCoeffs,
    ← map_mul, mul_comm, map_mul]

end ToeplitzInvolutionCounts.ShiftAlgebraAux

namespace ToeplitzInvolutionCounts

open ShiftAlgebraAux

/-- **Lemma 3(1).** For a field `F`, `n ≥ 1` and `θ ∈ F`, the evaluation map
`g ↦ g(Z_θ)` kills `x ^ n - θ`, has kernel exactly `(x ^ n - θ)` (so it
induces an injective `F`-algebra map `Φ_θ` on `F[x]/(x ^ n - θ)` sending
`∑ g_d x^d` to `∑ g_d Z_θ^d`), has image exactly `𝒞_θ` (`𝒞_0 = ℒ`), and
carries each constant `a` to the scalar matrix `a • 1`. -/
theorem shiftMatrix_aeval {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) (θ : F) :
    aeval (shiftMatrix n θ) (X ^ n - C θ) = 0 ∧
      RingHom.ker (aeval (shiftMatrix n θ) : F[X] →ₐ[F] Matrix (Fin n) (Fin n) F) =
        Ideal.span {X ^ n - C θ} ∧
      Set.range (aeval (shiftMatrix n θ) : F[X] →ₐ[F] Matrix (Fin n) (Fin n) F) =
        {T : Matrix (Fin n) (Fin n) F | IsThetaCirculant θ T} ∧
      ∀ a : F, aeval (shiftMatrix n θ) (C a) = Matrix.scalar (Fin n) a := by
  refine ⟨aeval_X_pow_sub_C n θ, ?_, ?_, fun a => ?_⟩
  · ext g
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact aeval_eq_zero_iff n hn θ g
  · ext T
    constructor
    · rintro ⟨g, rfl⟩
      rw [Set.mem_ofPred_eq, aeval_eq_circMat n hn]
      exact circMat_isThetaCirculant n θ _
    · intro hT
      exact ⟨polyOfCoeffs n (colZero T), by rw [aeval_polyOfCoeffs, ← eq_circMat hT]⟩
  · rw [aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    rfl

/-- **Lemma 3(2).** Transposition maps `ℒ` onto `𝒰` (and back), is
multiplicative on `ℒ`, and fixes every scalar matrix. -/
theorem transpose_lower_upper {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : Matrix (Fin n) (Fin n) F,
        IsLowerTriangularToeplitz T ↔ IsUpperTriangularToeplitz T.transpose) ∧
      (∀ A B : Matrix (Fin n) (Fin n) F,
        IsLowerTriangularToeplitz A → IsLowerTriangularToeplitz B →
          (A * B).transpose = A.transpose * B.transpose) ∧
      ∀ c : F, (Matrix.scalar (Fin n) c).transpose = Matrix.scalar (Fin n) c := by
  refine ⟨fun T => ?_, fun A B hA hB => ?_, fun c => ?_⟩
  · constructor
    · rintro ⟨hT, h⟩
      refine ⟨fun i j k l e => hT j i l k (by omega), fun i j hij => h j i hij⟩
    · rintro ⟨hT, h⟩
      refine ⟨fun i j k l e => hT j i l k (by omega), fun i j hij => h j i hij⟩
  · rw [← Matrix.transpose_mul, lower_commute n hA hB]
  · simp [Matrix.scalar_apply]

/-- `g(Z_θ) = 0` iff `X ^ n - θ` divides `g`. -/
theorem aeval_shiftMatrix_eq_zero_iff {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) (θ : F)
    (g : F[X]) :
    aeval (shiftMatrix n θ) g = 0 ↔ (X ^ n - C θ) ∣ g :=
  aeval_eq_zero_iff n hn θ g

/-- `c ↦ (∑ cᵢ Xⁱ)(Z_θ)` is a bijection from `Fin n → F` onto `𝒞_θ`. -/
theorem bijOn_aeval_shiftMatrix {F : Type*} [Field F] (n : ℕ) (hn : 1 ≤ n) (θ : F) :
    Set.BijOn (fun c : Fin n → F => aeval (shiftMatrix n θ) (polyOfCoeffs n c)) Set.univ
      {T : Matrix (Fin n) (Fin n) F | IsThetaCirculant θ T} := by
  refine ⟨fun c _ => ?_, fun c _ d _ h => ?_, fun T hT => ?_⟩
  · simp only [Set.mem_ofPred_eq, aeval_polyOfCoeffs]
    exact circMat_isThetaCirculant n θ c
  · simp only [aeval_polyOfCoeffs] at h
    rw [← circMat_colZero n θ c, h, circMat_colZero]
  · exact ⟨colZero T, trivial, by simp only [aeval_polyOfCoeffs]; exact (eq_circMat hT).symm⟩

end ToeplitzInvolutionCounts
