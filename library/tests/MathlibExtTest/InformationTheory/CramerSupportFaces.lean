/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CramerSupportFaces

open InformationTheory Set

-- The finite-support rate is unbounded beyond either end of the Bernoulli support.
example := (cramer_support_faces (fun _ : Bool => (1 : ℝ) / 2)
  (fun b => if b then (1 : ℝ) else 0) (by norm_num) (by norm_num)
  (a := 0) (b := 1) (by intro b; cases b <;> norm_num) ⟨false, rfl⟩ ⟨true, rfl⟩).2.2
  2 (by norm_num) 100
