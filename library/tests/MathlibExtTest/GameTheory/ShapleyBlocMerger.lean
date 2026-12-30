/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyBlocMerger
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.ShapleyBlocMerger MathlibExt.GameTheory.ShapleyValue

-- Two bloc members and one outsider share a unit; the bloc goes from two thirds to one half.
example : (2 : ℝ) / (2 + 1) - 1 / (1 + 1)=1 / 6 := by norm_num
example : (2 : ℝ) / (2 + 0) - 1 / (1 + 0)=0 := by norm_num

-- No bloc member is required but one outsider is: the representative receives zero, not half.
example : shapleyFormula (unanimity ((∅ : Finset Unit).disjSum {()})) (Sum.inl ()) = 0 := by
  simpa only [ite_true] using (veto_merger (∅ : Finset Unit) {()}).2

-- Two required bloc members and one outsider: the representative receives one half.
example : shapleyFormula (unanimity (({()} : Finset Unit).disjSum {()})) (Sum.inl ()) = 1 / 2 := by
  have h := (veto_merger (univ : Finset Bool) {()}).2
  simp at h; norm_num [h]
