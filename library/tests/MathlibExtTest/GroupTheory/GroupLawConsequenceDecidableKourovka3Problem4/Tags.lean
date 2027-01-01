/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Tags

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

example : ∃ l : Lamp, delta l (-5) (tag 2 1 (-1) (-3)) 1 = 1 ∧
    delta l 0 (tag 2 1 0 0) 1 = 0 ∧ delta l 5 (tag 2 1 1 3) 0 = 0 := by
  obtain ⟨l, h⟩ := guard 2 (fun _ x => if x = 3 then 1 else 0) (by
    intro q x hx
    split at hx <;> simp_all)
  refine ⟨l, ?_, ?_, ?_⟩
  · simpa using h 1 (by decide) (-1) (-3) 1
  · simpa using h 1 (by decide) 0 0 1
  · simpa using h 1 (by decide) 1 3 0

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
