/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EdgeObservationLessNoisy

open InformationTheory Finset

-- Two observations of the same endpoint pair are normalized even with deterministic labels.
example := by
  classical
  let p := fun (_ _ : Unit) (_ : Unit → Unit) => (1:ℝ)
  let W := fun (_ : Fin 2) (_ : Unit × Unit) (_ : Bool) => (1:ℝ)/2
  have h := edge_observation_less_noisy 2 (fun _ => ((),())) p (by simp [p]) (by simp [p]) W W
    (by intro i x; constructor <;> norm_num [W]) (by intro i x; constructor <;> norm_num [W])
    (by intros; rfl)
  exact h.1
