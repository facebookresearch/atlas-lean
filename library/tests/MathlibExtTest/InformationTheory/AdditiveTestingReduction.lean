/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AdditiveTestingReduction
import Mathlib.Algebra.Field.ZMod

open InformationTheory Finset

-- Binary symmetric flips and fair reference noise, with a deterministic input distribution.
example := additive_testing_reduction (fun x : ZMod 2 => if x=0 then (1:ℝ) else 0)
  (fun z => if z=0 then 3/4 else 1/4) (fun _ => (1:ℝ)/2)
  (by intro x; split <;> norm_num) (by simp)
