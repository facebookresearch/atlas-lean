/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugWindowTumorControlPenalty
import DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl

/-!
# Penalized control with an empty window

Use the unit-ball model with nonzero initial density. Lower the ceiling below the floor, so
that no supply is admissible for the constrained problem. Every positive penalty parameter
still admits a minimizer.
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.DrugWindowConcentration
open Domains.Biology.CancerGenomics.DrugWindowTumorControl
open DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl
open WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

namespace DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlPenalty

private noncomputable def emptyWindow : Problem 1 :=
  { ballProblem (fun _ => 1) 2 1 with sPlus := 0 }

example (ε : ℝ) (hε : 0 < ε) :
    (∃ y g u, emptyWindow.IsPenaltyOptimal ε y g u) ∧
      ¬ ∃ y g u, emptyWindow.IsAdmissible y g u := by
  have hP : emptyWindow.Hypotheses :=
    { ballProblem_hypotheses (y₀ := fun _ => 1) (memLp_const 1) two_pos one_pos with }
  refine ⟨exists_isPenaltyOptimal emptyWindow hP hε, ?_⟩
  rintro ⟨y, g, u, _, _, hw⟩
  exact not_inWindow_of_lt hP.t₀_pos.le (by norm_num [emptyWindow, ballProblem, ballModel])
    (by norm_num [emptyWindow, ballProblem]) _ hw

end DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlPenalty
