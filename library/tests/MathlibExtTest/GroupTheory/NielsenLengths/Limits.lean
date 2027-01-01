/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Limits

/-!
# Inverting a normalized word in the limit

The initial move and its inverse have the same limiting unit cost.
-/

namespace MathlibExt.NielsenLengths

example (s : Sequence) :
    ∃ (l : Filter ℕ) (D : Cost), s.Limits l D ∧ cost D [((0,true),(1,false))] = 1 := by
  obtain ⟨l,D,h,inv,_,_,one⟩ := s.extract
  refine ⟨l,D,h,?_⟩
  change D (move (0,true) (1,false)) = 1
  rw [← show (move ((0 : Fin 5),true) (1,true))⁻¹ = move (0,true) (1,false) from move_inv _ _,
    inv.1]
  exact one

end MathlibExt.NielsenLengths
