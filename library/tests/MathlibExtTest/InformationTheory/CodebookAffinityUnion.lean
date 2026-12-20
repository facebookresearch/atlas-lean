/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CodebookAffinityUnion

open InformationTheory Real Finset

-- The identity channel and two distinct constant words satisfy the pairwise bound.
example := (codebook_affinity_union 1 (fun i : Bool => fun _ => i)
  (fun x y : Bool => if x = y then (1 : ℝ) else 0)
  (by intro x y; split <;> norm_num) (by intro x; cases x <;> norm_num)
  (fun y => y 0) (by intro i y; simp; split <;> norm_num)).1
