/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SixLinkPedestalTwin
import Mathlib.Tactic

open InformationTheory

-- For this ring a second physical pedestal two units lower is possible;
-- no other nonzero shift can be absorbed by six positive gain parameters.
example (h : ℝ) : (∃ U V W X Y Z : ℝ, 0<U ∧ 0<V ∧ 0<W ∧ 0<X ∧ 0<Y ∧ 0<Z ∧
    U*V=1+h ∧ V*W=2+h ∧ W*X=10+h ∧ X*Y=25+h ∧ Y*Z=10+h ∧ Z*U=2+h) ↔
    h=0 ∨ h=2 := by
  have eq := six_link_pedestal_twin 1 1 2 5 5 2 h
  norm_num at eq ⊢; apply eq.trans; constructor
  · rintro ⟨_,_,_,_,_,_,e|e⟩
    · exact Or.inl e
    · right; linarith only [e]
  · rintro (rfl|rfl) <;> norm_num
