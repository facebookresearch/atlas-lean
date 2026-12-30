/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.WP

/-! Checks for the weakest-precondition rules of log-space register programs. -/

namespace Cslib.Complexity.LogReg

open Function

/-- `Nat.succ` iterated `n` times from `0` is `n`. -/
private theorem succ_iterate_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- A counting loop that increments `r₀` once per unit of `r₁` ends with `r₀ = n`. -/
example (n B : ℕ) (hn : n < B) (σ : Regs 3) (hσ : Bdd B σ) (h0 : σ 0 = 0) (h1 : σ 1 = n)
    (h2 : σ 2 = 0) : WP [] B (forLoop 2 1 (.prim (.inc 0))) σ fun σ' => σ' 0 = n := by
  refine WP.forLoop' (a := 0) (by decide) (fun a τ => τ 0 = a) Nat.succ
    (fun a τ v h => by rw [update_of_ne (by decide)]; exact h)
    (fun i hi τ hτ hr hz hk => WP.inc hτ (by rw [hr, succ_iterate_zero]; omega)
      ⟨by simp [hr], by simp, by simp [hz]⟩) hσ h0 h2 ?_
  intro σ' hr _ _
  rw [hr, succ_iterate_zero, h1]

#print axioms WP.loop
#print axioms WP.forLoopI
#print axioms WP.seq

end Cslib.Complexity.LogReg
