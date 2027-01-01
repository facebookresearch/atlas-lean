/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.FinitePresentation

namespace MathlibExt.GroupTheory.OrderableWordProblem

example (p : FreeGroup Bool →* Equiv.Perm Unit) :
    Group.IsFinitelyPresented (Extension p) := by
  refine extension_presentation p () (fun y => ⟨1, Subsingleton.elim _ _⟩)
    (Set.range FreeGroup.of) (Set.finite_range _) (fun _ _ => Subsingleton.elim _ _) ?_
  intro h _
  rw [FreeGroup.closure_range_of]
  exact Subgroup.mem_top h

example (p : FreeGroup Bool →* Equiv.Perm Bool) (h : FreeGroup Bool) (e : p h true = false) :
    ¬ Commute (actor p h) (vertex p true) := by
  rw [commute_vertex, e]
  decide

end MathlibExt.GroupTheory.OrderableWordProblem
