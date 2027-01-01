/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Energy

open MathlibExt.GraphTheory.CayleyReturn

example {G : Type*} [Group G] (S B : Finset G) (c : ℝ) :
    energy S B (fun _ ↦ c) = 0 := by simp [energy]
