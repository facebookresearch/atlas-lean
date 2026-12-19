/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees

import Mathlib.Tactic.FinCases

/-!
# Infinite Littlestone tree tests

On a one-point domain, the class of both constant Boolean concepts admits a depth-one
Littlestone tree, since the realizing concept may depend on the path. The class containing only
the constant `false` concept does not, since none of its concepts labels the root `true`.
-/

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

example : HasLittlestoneTree ({fun _ => true, fun _ => false} : ConceptClass Unit Bool) 1 := by
  unfold HasLittlestoneTree IsLittlestoneTree
  refine ⟨fun _ => (), fun y hy => ?_⟩
  rcases y with _ | ⟨b, _ | ⟨c, l⟩⟩
  · exact ⟨fun _ => true, Or.inl rfl, fun i => absurd i.isLt (by simp)⟩
  · refine ⟨fun _ => b, ?_, fun i => ?_⟩
    · cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · fin_cases i
      rfl
  · exfalso
    have hlen : (b :: c :: l).length ≤ 1 := by exact_mod_cast hy
    simp at hlen

example : ¬ HasLittlestoneTree ({fun _ => false} : ConceptClass Unit Bool) 1 := by
  unfold HasLittlestoneTree IsLittlestoneTree
  rintro ⟨x, hx⟩
  obtain ⟨h, hh, hval⟩ := hx [true] (by simp)
  rw [Set.mem_singleton_iff] at hh
  subst hh
  exact absurd (hval ⟨0, by simp⟩) (by simp)

end Cslib.MachineLearning.Littlestone
