/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.QuadraticCharacterProfileRigidity

open MetaMathlibExt Polynomial
local instance qcprInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩

example (f g : (ZMod 5)[X]) (hf : f.natDegree=2) (hg : g.natDegree=2)
    (h : ∀ t, quadraticChar (ZMod 5) (f.eval t)=quadraticChar (ZMod 5) (g.eval t)) :
    ∃ c : ZMod 5, IsSquare c ∧ f=C c*g := by
  obtain ⟨c,_,hs,he⟩ := (quadratic_character_profile_rigidity (by decide) f g hf hg).1 h
  exact ⟨c,hs,he⟩
