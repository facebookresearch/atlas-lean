/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TwoAmplitudeNormalizedPairQueryFaults
public meta import CSLibExt.Complexity.BooleanFunctions.TwoAmplitudeNormalizedPairQueryFaults

import Mathlib.Tactic
open MassProbe Finset

example : bill (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) (fun _ => 7)
    (fun _ => 1/2) (fun i => if i=0 then 1/3 else 2/3) = 0 := by norm_num [bill]
example : |(2/7 : ℚ)| ≠ |(1/7 : ℚ)| := by norm_num

private def rival : Fin 5 → ℚ := ![1/4,3/20,3/20,3/20,3/10]
example : (∑ i, rival i) = 1 ∧ bill (fun _ : Fin 3 => (0 : Fin 5))
    (fun j => ⟨j.val+1,by omega⟩) (fun _ => 1) (fun _ => 1/5) rival = 0 := by
  norm_num [rival,bill,Fin.sum_univ_five,Fin.sum_univ_three]
