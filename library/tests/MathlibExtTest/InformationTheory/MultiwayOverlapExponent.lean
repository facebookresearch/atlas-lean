/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MultiwayOverlapExponent

open InformationTheory Real Filter Finset
open scoped Topology

-- With three equally likely labels and no observation, MAP error is 2/3 for every block size.
example := by
  have h := multiway_overlap_exponent (I := Fin 3) (fun _ => Unit)
    (fun _ _ _ => (1 : ℝ) / 3) (by norm_num) (by intro n; norm_num) (fun _ _ => 0)
    (by intros; rfl) ⟨(0,1), by decide⟩
  have b := (h.1 1).2.2
  norm_num [Fin.sum_univ_succ] at b
  exact b
