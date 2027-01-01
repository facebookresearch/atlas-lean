/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReflectedShortfallProbeSwitch
import Mathlib.Tactic

open InformationTheory Set

-- For radii one and three halves a short centered pair misses the true maximum,
-- whereas the tail pair and the longer centered pair attain their respective maxima.
example : let C := fun h t : ℝ => max (-h) (min h t)
    let D := fun t => (3/2)*C 1 t-C (3/2) t
    let V := fun d t => |D (t+d)-D t|
    (¬IsGreatest (Set.range (V (3/4))) (V (3/4) (-(3/4)/2))) ∧
      IsGreatest (Set.range (V (3/4))) (V (3/4) 1) ∧
      IsGreatest (Set.range (V (5/4))) (V (5/4) (-(5/4)/2)) := by
  intro C D V
  have a := reflected_shortfall_probe_switch (3/2) 1 (3/4) (by norm_num) (by norm_num)
  have b := reflected_shortfall_probe_switch (3/2) 1 (5/4) (by norm_num) (by norm_num)
  simp only [one_mul] at a b
  refine ⟨fun wrong => ?_,?_,?_⟩
  · have eq := wrong.unique a.1; have no := a.2.1.mp eq; norm_num at no
  · have h : V (3/4) 1 = _ := a.2.2.mpr (by norm_num)
    rw [h]; exact a.1
  · have h : V (5/4) (-(5/4)/2) = _ := b.2.1.mpr (by norm_num)
    rw [h]; exact b.1
