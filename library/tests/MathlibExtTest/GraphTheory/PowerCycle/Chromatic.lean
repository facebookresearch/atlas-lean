/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.PowerCycle.Chromatic
import MathlibExt.GraphTheory.PowerCycle.Gadgets

/-!
# Tests for power cycles

Read the theorem on arbitrary vertex types and check that the two-step convention
for intermediate circuits does not force a two-step cycle. Check the distinct
open and closing budgets, including the protected arm only in the open budget.
-/

open SimpleGraph Finset
open MathlibExt.GraphTheory.PowerCycle
open MathlibExt.GraphTheory.ErdosProblem63Wanted

namespace MathlibExtTest.GraphTheory.PowerCycle

example {V : Type*} (G : SimpleGraph V) (h : G.chromaticNumber = ⊤) (N : ℕ) :
    ∃ n > N, ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.length = 2 ^ n := by
  obtain ⟨n, hn, c⟩ := conjecture_holds G h (N + 1)
  exact ⟨n, hn, mem_cycleLengths.mp c⟩

example {V : Type*} {G : SimpleGraph V} {x y : V} (e : G.Adj x y) :
    Circuit G 2 ∧ 2 ∉ G.cycleLengths := by
  refine ⟨⟨x, [y], by simp [Route, e, e.symm], by simp [e.ne], rfl⟩, ?_⟩
  rintro ⟨z, p, hp, he⟩
  have := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  omega

example {N n D : ℕ} {a : ℝ} (s : Scale N n D a) (f : ℕ)
    (h : f ≤ 10 * s.y ^ 250 * s.y ^ 60) :
    ((s.y ^ 700 + f : ℕ) : ℝ) ≤ s.c * ((s.y ^ 1000 - 1 : ℕ) : ℝ) ^ a / 2 ∧
      (f : ℝ) ≤ s.c * ((s.y ^ 700 - 1 : ℕ) : ℝ) ^ a / 2 :=
  ⟨(Nat.cast_le.mpr (Nat.add_le_add_left h _)).trans s.budgets.1,
    (Nat.cast_le.mpr h).trans s.budgets.2⟩

end MathlibExtTest.GraphTheory.PowerCycle
