/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Coding
import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Drawing

open MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    intervalFilamentGraphRecognitionDec :=
  satDec_polyManyOneRed_intervalFilamentGraphRecognition

example : IntervalFilamentGraphRecognitionFeasible (encodeGraph []) :=
  (encodeGraph_spec []).2.mpr (net_of_split ((split_clauses_iff []).mpr
    ⟨fun _ => 0, by simp [Cslib.Complexity.Karp.ColProper]⟩))

example : ¬IntervalFilamentGraphRecognitionFeasible (encodeGraph [(0, 0)]) := by
  intro h
  obtain ⟨a, b, f, H⟩ := (encodeGraph_spec _).2.mp h
  obtain ⟨c, hc⟩ := (split_clauses_iff _).mp (split_of_net (arc_irrefl _) H)
  exact hc (0, 0) (by simp) rfl
