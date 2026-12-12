/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnlabelledFragmentMomentDoubling
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- Matching three moments of the short piece of a unit stick leaves just
-- that same experiment or a fair selection on a stick of length one half.
example (s p : ℝ) (sp : 0<s) :
    let M := fun (l a : ℝ) (j : ℕ) => l^j*2*((1-a)*(∫ u in (0:ℝ)..(1/2),u^j)+
      a*(∫ u in (1/2:ℝ)..1,u^j))
    (M s p 1=M 1 0 1 ∧ M s p 2=M 1 0 2 ∧ M s p 3=M 1 0 3) →
      (s=1 ∧ p=0) ∨ (s=1/2 ∧ p=1/2) := by
  intro M obs
  rcases (unlabelled_fragment_moment_doubling s 1 p 0 sp (by norm_num)).mp obs with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith only [h.1],h.2.1⟩
  · norm_num at h
