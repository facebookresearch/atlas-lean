/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindCascadedAffinityCalibration
import Mathlib.Tactic

open InformationTheory Set

-- Ordering the source means and recording their positive sum fixes both label conventions.
example (X Y R : ℝ) (h : |X|<1 ∧ |Y|<1 ∧ X<Y ∧ 0<X+Y ∧ R∈Ioo (0:ℝ) 1) :
    let F:=fun x y t : ℝ=>t*x*y+Real.sqrt ((1-t*x^2)*(1-t*y^2))
    (F X Y 1,F X Y R,F X Y (R^2))=
      (F (-1/3) (2/3) 1,F (-1/3) (2/3) (1/4),F (-1/3) (2/3) ((1/4)^2)) →
      X= -1/3 ∧ Y=2/3 ∧ R=1/4 := by
  intro F hit; obtain ⟨u,v,ord,sign,rp⟩:=h
  have law:=blind_cascaded_affinity_calibration X Y R (-1/3) (2/3) (1/4)
    ⟨u,v,ord.ne,rp⟩ (by norm_num)
  obtain ⟨rate,pair⟩:=law.2.2.mp hit
  rcases pair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨a,b,rate⟩
  all_goals exfalso; linarith
