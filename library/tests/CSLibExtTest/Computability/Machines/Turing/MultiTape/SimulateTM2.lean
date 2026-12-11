/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.SimulateTM2

/-! Tests for `sim_decides_of_stackBounded`: the start configuration holds the reversed input on
the input stack, and the simulation theorem turns a stack-bounded multi-stack decider into a
multi-tape decider with an explicit space bound. -/

namespace CSLibExtTest.Computability.Machines.Turing.MultiTape.SimulateTM2

open MetaMathlibExt.TM2MultiTape

/-- The start configuration puts the input, reversed, on the input stack. -/
example (tm : Turing.FinTM2) (ι : Bool → tm.Γ tm.k₀) (x : List Bool) :
    (start tm ι x).stk tm.k₀ = (x.map ι).reverse := by
  simp [start]

/-- A stack-bounded multi-stack decider gives a multi-tape decider in space `O(n + H n)`. -/
example (tm : Turing.FinTM2) (ι : Bool → tm.Γ tm.k₀) (out : tm.σ → Bool)
    (f : List Bool → Bool) (H : ℕ → ℕ)
    (hrun : ∀ x, ∃ T vT ST, (flip bind tm.step)^[T] (some (start tm ι x)) =
      some ⟨none, vT, ST⟩ ∧ out vT = f x)
    (hb : ∀ x j c, (flip bind tm.step)^[j] (some (start tm ι x)) = some c →
      ∀ k, (c.stk k).length ≤ H x.length) :
    Cslib.Turing.MultiTapeTM.Decides (sim tm ι out) {x | f x = true} :=
  (sim_decides_of_stackBounded tm ι out f H hrun hb).1

end CSLibExtTest.Computability.Machines.Turing.MultiTape.SimulateTM2
