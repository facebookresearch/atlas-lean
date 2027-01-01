/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NisanWigderson.SeedMajority
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.KeyTheorems
open Cslib.Complexity.NisanWigderson

-- A tie counts as a majority.
example : seedMajority (fun q => q.2.headD false) ([], [[true], [false]]) = true := by decide

-- One acceptance among three seeds is not a majority.
example : seedMajority (fun q => q.2.headD false) ([], [[true], [false], []]) = false := by
  decide

-- The test may read the input: here it compares the heads of the input and the seed.
example : seedMajority (fun q => q.1.headD false == q.2.headD false)
    ([true], [[true], [true], [false]]) = true := by decide

-- An empty seed list accepts every input.
example : (fun _ : List Bool => true) ∈ P := by
  have hgen : IsPolyTime (fun _ : List Bool => ([] : List (List Bool))) :=
    PHCollapse.polyDecode (PHCollapse.polyConst [])
  exact mem_P_of_seedMajority (isPolyTime_heads fun _ _ => true) hgen fun x => by simp
