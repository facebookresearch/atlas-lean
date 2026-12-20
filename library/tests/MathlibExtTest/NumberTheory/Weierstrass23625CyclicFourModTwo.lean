/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Weierstrass23625CyclicFourModTwo

open MetaMathlibExt WeierstrassCurve.Affine

example : let W : WeierstrassCurve.Affine (ZMod 2) := ⟨1,0,0,0,1⟩
    ∃ P : W.Point, addOrderOf P = 4 := by
  obtain ⟨_,_,h,_,_,_,_,_,ord,_⟩ := weierstrass_23625_cyclic_four_mod_two
  exact ⟨Point.some 1 1 h,ord⟩
