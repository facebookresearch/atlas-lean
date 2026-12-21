/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.NonbinaryCheckConvolution
import Mathlib.Algebra.Field.ZMod

open InformationTheory Finset

-- Ternary check, nonunit-as-integer coefficient 2, and an incoming point mass at 1.
example := (nonbinary_check_convolution (fun _ : Unit => (2 : ZMod 3)) 2 1 (by decide)
  (fun _ y => if y=1 then 1 else 0) (by intros; split <;> norm_num) (by simp)).2.1
