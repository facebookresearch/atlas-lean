/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ConditionalGVGenerator
import Mathlib.Tactic

namespace ConditionalGVTest
open Cslib.CodingTheory Cslib.CodingTheory.ConditionalGV Matrix Finset

-- With two input bits the three nonzero messages and the radius-two ball of size 29
-- leave a strict margin: 3 * 29 < 128. The particular greedy matrix, not just some code,
-- has the promised dimension and distance.
example : let G := columns (F := ZMod 2) (k := 2) 3 7 (fun _ ↦ 0)
    Module.finrank (ZMod 2) (LinearCode.ofGenerator G) = 2 ∧
      (3 : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist := by
  exact code_parameters (ZMod 2) 2 7 3 (by decide) (by rw [ZMod.card]; decide)

-- For one bit and one column, every minimizing tie-break must select the nonzero entry.
example : columns (F := ZMod 2) (k := 1) 1 1 (fun _ ↦ 0) 0 0 = 1 := by
  let G := columns (F := ZMod 2) (k := 1) 1 1 (fun _ ↦ 0)
  have h := columns_correct (ZMod 2) 1 1 1 (by decide) (by decide +kernel)
  have hw := h.2 (fun _ ↦ 1) (fun hz ↦ one_ne_zero (congrFun hz 0))
  change 1 ≤ hammingNorm ((fun _ ↦ 1) ᵥ* G) at hw
  have hn : G 0 0 ≠ 0 := by
    intro hz
    have he : (fun _ ↦ 1) ᵥ* G = 0 := by
      funext j; have : j = 0 := Fin.eq_zero j; subst j; simp [vecMul, dotProduct, hz]
    rw [he, hammingNorm_zero] at hw; omega
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hn

end ConditionalGVTest
