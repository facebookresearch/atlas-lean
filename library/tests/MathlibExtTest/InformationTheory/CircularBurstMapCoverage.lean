/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CircularBurstMapCoverage
import Mathlib.Tactic

open Finset InformationTheory

-- Four letters on twelve positions, two possible shifts: uneven gaps 2,2,3,5
-- still attain the optimum. Clustering all four letters covers only five outputs.
example : let good := fun g : List ℕ => g.length=4 ∧ g.sum=12 ∧ ∀ n ∈ g,0<n
    let C := fun g : List ℕ => (g.map fun n => ((range n).filter fun j => j<2).card).sum
    let V := {v | ∃ g,good g ∧ C g=v}
    IsGreatest V 8 ∧ IsLeast V 5 ∧ C [2,2,3,5]=8 ∧ C [1,1,1,9]=5 := by
  intro good C V
  have h := circular_burst_map_coverage 12 4 2 (by decide) (by decide) (by decide)
  exact ⟨h.1,h.2.1,by decide,by decide⟩
