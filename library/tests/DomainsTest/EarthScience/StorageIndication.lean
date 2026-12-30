/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.StorageIndication
import Mathlib.Tactic.NormNum

/-! # Tests for the level-pool storage indication -/

open EarthScience

-- With a closed outlet the indication still varies with stage.
example :
    let p := storageIndication 0 6 (by norm_num) id (fun _ => 0)
      continuousOn_id strictMonoOn_id rfl continuousOn_const monotoneOn_const rfl 3 (by norm_num)
    p.1 ⟨0, by norm_num⟩ = 0 ∧ p.1 ⟨3, by norm_num⟩ = 1 ∧ p.2 = Set.Icc 0 2 := by
  norm_num [storageIndication]

-- A table indexed by outflow, with a time step different from the half-flow divisor.
example :
    let p := storageIndication 0 8 (by norm_num) id id
      continuousOn_id strictMonoOn_id rfl continuousOn_id monotoneOn_id rfl 4 (by norm_num)
    p.1 ⟨8, by norm_num⟩ = 6 ∧ p.2 = Set.Icc 0 6 := by
  norm_num [storageIndication]
