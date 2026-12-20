/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockInterchange

set_option autoImplicit false

open Equiv Equiv.Perm

namespace Cslib.Complexity.PermutationConsensus

-- Two adjacent singleton exchanges are necessary: either component uses one move.
example :
    within (.moves .blockInterchange) (separatedUnion [2, 1] [2, 1])
      (List.range' 1 5) 2 = true := by
  apply (blockUnion_toIdentity [2, 1] [2, 1] (by decide) (by decide) 2).2
  exact ⟨1, by decide, by decide, by decide⟩

example : within (.moves .blockInterchange) (separatedUnion [2, 1] [2, 1])
    (List.range' 1 5) 1 = false := by decide

-- With no movable letters on the left, the whole budget may go to the right.
example : within (.moves .blockInterchange) (separatedUnion [] [2, 1])
    (List.range' 1 3) 1 = true := by
  apply (blockUnion_toIdentity [] [2, 1] (List.Perm.refl []) (by decide) 1).2
  exact ⟨0, by decide, by decide, by decide⟩

-- With no movable letters on the right, budget zero suffices for the two empty rows.
example : within (.moves .blockInterchange) (separatedUnion [] [])
    (List.range' 1 1) 0 = true := by
  apply (blockUnion_toIdentity [] [] (List.Perm.refl []) (List.Perm.refl []) 0).2
  exact ⟨0, by decide, by decide, by decide⟩

end Cslib.Complexity.PermutationConsensus
