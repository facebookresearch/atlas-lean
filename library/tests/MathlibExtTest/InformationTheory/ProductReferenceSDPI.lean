/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ProductReferenceSDPI

open InformationTheory Real

-- The equivalence permits the nonuniform reference (one quarter, three quarters).
example := product_reference_sdpi (fun x : Bool => if x then (1 : ℝ) / 4 else 3 / 4)
  (fun x y : Bool => if x = y then 4 / 5 else 1 / 5)
  (by intro x; cases x <;> norm_num) (by norm_num)
  (by intro x y; split <;> norm_num) (by intro x; cases x <;> norm_num) (1 / 2)
