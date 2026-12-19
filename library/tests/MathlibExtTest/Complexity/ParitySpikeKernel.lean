/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParitySpikeKernel
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (four : F.card=4) (x : BoolCube n) :
    (∑ y ∈ univ.erase x, ((∑ S ∈ F, cubeChi n S x*cubeChi n S y)/4)^2) = (2:ℝ)^n/4-1 := by
  have h := (parity_spike_kernel F (card_pos.mp (by omega)) x).2.1
  simpa [four] using h
