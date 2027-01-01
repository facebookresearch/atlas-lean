/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.SpirometryRepeatability
import Mathlib.Tactic.NormNum

open Domains.Biology.Physiology WantedExt.Biology.ForcedExpiratoryVolumesWanted

-- A single acceptable maneuver cannot fill both positions.
example : ¬ spirometryRepeatable (n := 1) 25 false (fun _ t => t) (fun _ => 0)
    (fun _ => 2) (by intro; norm_num) := by
  rintro ⟨i, j, hij, -⟩
  exact hij (Subsingleton.elim i j)

-- The same two maneuvers tie on FEV₁ but differ by too much on FVC.
example :
    let V := fun (i : Fin 2) (t : ℝ) => if t ≤ 1 then t else if i = 0 then 2 else 3
    let passes := fun fvc => spirometryRepeatable 25 fvc V (fun _ => 0) (fun _ => 2)
      (by intro; norm_num)
    passes false ∧ ¬ passes true := by
  norm_num [spirometryRepeatable, forcedExpiratoryVolumes, Fin.exists_fin_succ, Fin.forall_fin_succ]

-- At six the tolerance can be either 10% of the largest reading or the 0.100 L floor.
-- Above six the 0.150 L bound applies instead. All three endpoints are inclusive.
example :
    let passes := fun (age x y : ℝ) => spirometryRepeatable age false
      (fun (i : Fin 2) t => if i = 0 then x * t else y * t) (fun _ => 0) (fun _ => 2)
      (by intro; norm_num)
    passes 6 1.8 1.62 ∧ ¬ passes 6 1.8 1.61 ∧ passes 6 0.8 0.7 ∧ ¬ passes 6 0.8 0.69 ∧
      ¬ passes 6.5 1.8 1.62 ∧ passes 7 1.8 1.65 := by
  norm_num [spirometryRepeatable, forcedExpiratoryVolumes, Fin.exists_fin_succ,
    Fin.forall_fin_succ, max_def]

-- Agreement of the two lower readings does not suffice.
example : ¬ spirometryRepeatable 25 false (fun (i : Fin 3) t => if i = 0 then 2 * t else t)
    (fun _ => 0) (fun _ => 2) (by intro; norm_num) := by
  norm_num [spirometryRepeatable, forcedExpiratoryVolumes, Fin.exists_fin_succ, Fin.forall_fin_succ]
