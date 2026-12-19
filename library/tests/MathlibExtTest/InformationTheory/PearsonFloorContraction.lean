/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PearsonFloorContraction

open InformationTheory

-- The quadratic generator itself has unit remainder coefficient and zero linear term.
example (q : Bool → ℝ) (hq : ∀ x, 0 < q x) (qn : ∑ x, q x = 1) (c : ℝ) :=
  pearson_floor_contraction q (fun x y : Bool => if x = y then 1 else 0) hq qn
    (by intro x y; split <;> norm_num) (by simp) (fun z => (z - 1)^2) (fun _ => 1)
    0 c (by intro h; ring) continuousAt_const (by norm_num)
