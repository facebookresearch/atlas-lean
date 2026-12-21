/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SevastyanovLongestEdges

@[expose] public section

open SevastyanovTree

example (ν : MeasureTheory.Measure AgeDependentBranching.LifeMark)
    [MeasureTheory.IsProbabilityMeasure ν] (u : List ℕ) :
    (treeLaw ν).map (fun ω ↦ ω u) = ν := MeasureTheory.Measure.infinitePi_map_eval _ _

private def family : Marks
  | [] => (⟨2, by norm_num⟩, 2)
  | _ :: _ => (⟨1, by norm_num⟩, 0)

example : [1] ∈ edges family 2 .pendant ∧ [2] ∉ edges family 2 .pendant ∧
    [] ∈ edges family 2 .interior ∧ [] ∉ edges family 2 .pendant := by
  norm_num [edges, occurs, family, birth, death]

example : edgeLength family 2 [1] = 0 ∧ edgeLength family 2 [] = 2 ∧
    edgeLength family 3 [0] = 1 := by norm_num [edgeLength, family, birth, death]

example : longest family 3 .pendant = ⊥ := by
  apply (longest_eq_finset_sup (ω := family) (t := 3) (k := .pendant) ∅ ?_).trans
    Finset.sup_empty
  ext u
  cases u with
  | nil => norm_num [edges, family, death, birth]
  | cons i u =>
    cases u with
    | nil => norm_num [edges, family, death, birth]
    | cons j v => simp [edges, occurs, family]
