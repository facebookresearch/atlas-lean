/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CompressedIndependenceConverse

open InformationTheory Real Finset

-- A correlated symmetric bit pair, with a noisy one-bit compressor and a soft equality test.
example := compressed_independence_converse
  (fun x y : Bool => if x = y then (3 : ℝ) / 8 else 1 / 8)
  (fun x w : Bool => if x = w then (3 : ℝ) / 4 else 1 / 4)
  (by intros; split <;> norm_num) (by norm_num) (by intros; split <;> norm_num)
  (by intro x; cases x <;> norm_num)
  (fun z : Bool × Bool => if z.1 = z.2 then (3 : ℝ) / 4 else 1 / 4)
  (by intro z; split <;> constructor <;> norm_num)
