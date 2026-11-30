/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Defs
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 1(a), inseparability clause

`X ^ (p ^ a m) - θ = (X ^ m - β) ^ (p ^ a)` with `X ^ m - β` squarefree.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

/-- **Theorem 1(a), inseparability clause.** For odd `q` with characteristic
`p`, `n ≥ 1` written `n = p ^ a * m` with `p ∤ m`, and `θ ∈ 𝔽_q^×`: there is a
unique `β` with `β ^ (p ^ a) = θ`; it is nonzero, `x ^ n - θ = (x ^ m - β) ^ (p ^ a)`,
`x ^ m - β` is squarefree, and `r_n(θ)` equals the number of distinct monic
irreducible factors of `x ^ m - β`. -/
theorem xPow_sub_C_inseparable (F : Type*) [Field F] [Fintype F] (q : ℕ)
    (hcard : Fintype.card F = q) (hq : Odd q) (n a m : ℕ) (hn : 1 ≤ n)
    (hnm : n = ringChar F ^ a * m) (hm : ¬ ringChar F ∣ m) (θ : F) (hθ : θ ≠ 0) :
    (∃! β : F, β ^ (ringChar F ^ a) = θ) ∧
      ∀ β : F, β ^ (ringChar F ^ a) = θ →
        β ≠ 0 ∧ X ^ n - C θ = (X ^ m - C β) ^ (ringChar F ^ a) ∧
          Squarefree (X ^ m - C β) ∧
          numMonicIrreducibleFactors (X ^ n - C θ) =
            numMonicIrreducibleFactors (X ^ m - C β) := by
  classical
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  have hpp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hpp⟩
  have hpow0 : p ^ a ≠ 0 := pow_ne_zero a hpp.ne_zero
  -- `x ↦ x ^ (p ^ a)` is injective (reduced ring), hence bijective on the finite field.
  have hinj : Function.Injective fun x : F => x ^ (p ^ a) := iterateFrobenius_inj F p a
  have hbij : Function.Bijective fun x : F => x ^ (p ^ a) := hinj.bijective_of_finite
  refine ⟨?_, fun β hβ => ?_⟩
  · obtain ⟨β, hβ⟩ := hbij.2 θ
    exact ⟨β, hβ, fun γ hγ => hinj (hγ.trans hβ.symm)⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hθ (by rw [← hβ, zero_pow hpow0])
  have hfac : X ^ n - C θ = (X ^ m - C β) ^ (p ^ a) := by
    rw [sub_pow_char_pow, ← pow_mul, ← C_pow, hβ, hnm, mul_comm]
  have hsf : Squarefree (X ^ m - C β) := (separable_X_pow_sub_C' p m β hm hβ0).squarefree
  refine ⟨hβ0, hfac, hsf, ?_⟩
  unfold numMonicIrreducibleFactors
  rw [hfac, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.toFinset_nsmul _ _ hpow0]

end ToeplitzInvolutionCounts
