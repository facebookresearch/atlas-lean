/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Hardness

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec independentSetK33FreeDec :=
  satDec_polyManyOneRed_independentSetK33Free

example (w : List Bool) (h : Cslib.CookLevin.satDec w = true) :
    ∃ y, independentSetK33FreeDec y = true := by
  obtain ⟨f, _, hf⟩ := satDec_polyManyOneRed_independentSetK33Free
  exact ⟨f w, (hf w).symm.trans h⟩
