/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CompassCuts

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F)
    {e : Dart} (he : e ∈ sides F) :
    owner F e ∉ blocked F e.dir (owner F e.rev) := by
  intro hm
  have hn := h.blocked_next he rfl hm
  exact (mem_blocked.mp hn).2 .refl

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) {o : List Step}
    (ho : o ∈ F) (ha : (blocked F 0 o).Nonempty) :
    (primary (touching F (blocked F 0 o))).card <
      (touched F (blocked F 0 o)).card + (blocked F 0 o).card := by
  have he := h.blocked_bound ho ha
  rwa [← card_primary (fun _ => h.touching_rev), Nat.mul_lt_mul_left (by decide : 0 < 2)] at he

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
