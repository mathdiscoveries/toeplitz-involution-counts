/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzInvolutionCounts.Idempotents

/-!
# Theorem 1(a) (odd `q`)

`φ(n, q) = 2 + ∑_θ (2 ^ r_n(θ) - 2)` for odd `q`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

@[expose] public section

open Polynomial

namespace ToeplitzInvolutionCounts

/-- **Theorem 1(a), odd `q`.** For every `n ≥ 1`,
`φ(n, q) = 2 + ∑_{θ ∈ 𝔽_q^×} (2 ^ {r_n(θ)} - 2)`. -/
theorem involutionCount_of_odd (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hcard : Fintype.card F = q) (hq : Odd q) (n : ℕ) (hn : 1 ≤ n) :
    (involutionCount F n : ℤ) =
      2 + ∑ θ : Fˣ, ((2 : ℤ) ^ numMonicIrreducibleFactors (X ^ n - C (θ : F)) - 2) := by
  rw [← idempotentCount_eq_involutionCount_of_odd F q hcard hq n hn]
  exact idempotentCount_eq F n hn

end ToeplitzInvolutionCounts
