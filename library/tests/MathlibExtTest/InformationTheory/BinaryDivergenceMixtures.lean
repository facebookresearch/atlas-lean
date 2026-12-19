/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryDivergenceMixtures

open InformationTheory

-- A zero target mass is allowed; all three reference masses are positive.
example := binary_divergence_mixtures (fun i : Fin 3 => if i=0 then (1:ℝ) else 0)
  (fun _ => (1:ℝ)/3) (by intro i; split <;> norm_num) (by norm_num) (by simp) (by norm_num)
