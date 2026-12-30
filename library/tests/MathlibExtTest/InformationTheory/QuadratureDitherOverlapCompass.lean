/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadratureDitherOverlapCompass
import Mathlib.Tactic

open InformationTheory

-- Starting halfway through the final quadrant gives two distinct readings;
-- a floor of three and gain eight are recovered even after wraparound.
example : let V := fun i : ℕ => let t : ℝ := ((1/2:ℝ)+(((3+i)%4:ℕ):ℝ))/4
            3+8*t*(1-t)
    let X := 4*(V 0-V 2); let Y := 4*(V 1-V 3)
    |X|+|Y|=8 ∧ (V 0+V 1+V 2+V 3)/4-5*8/32-|X*Y|/(16*8)=3 := by
  intro V X Y
  have h := quadrature_dither_overlap_compass 3 8 (1/2) (by norm_num)
    (by constructor <;> norm_num) (3 : Fin 4)
  change |X|+|Y|=8 ∧ (V 0+V 1+V 2+V 3)/4-5*(|X|+|Y|)/32-
    |X*Y|/(16*(|X|+|Y|))=3 at h
  have e := h.2
  rw [h.1] at e
  exact ⟨h.1,e⟩
