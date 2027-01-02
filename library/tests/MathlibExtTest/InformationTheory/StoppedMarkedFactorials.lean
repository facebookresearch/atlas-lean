/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StoppedMarkedFactorials
import Mathlib.Tactic

open Finset InformationTheory

-- Uniformly shuffle eight items, five marked, and stop at the third mark. The inverse of the
-- number of pairs among the earlier draws is unbiased for 5/14.
example : let weight := fun i : ℕ =>
      (((i+2).choose 2:ℝ)*((3-i+2).choose 2:ℝ))/56
    (∑ i ∈ range 4,weight i*(1/(i+2).choose 2))=5/14 := by
  intro weight
  have cert := (stopped_marked_factorials 2 2 3).2 2 (by decide)
  norm_num [weight,Nat.choose] at cert ⊢
  exact cert
