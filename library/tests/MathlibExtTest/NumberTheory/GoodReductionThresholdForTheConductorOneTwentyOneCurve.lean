/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoodReductionThresholdForTheConductorOneTwentyOneCurve

import Mathlib

open WeierstrassCurve

example {K : Type*} [Field K] [CharZero K] (O : Subring K) (v : K → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hO : ∀ x : K, x ≠ 0 → (x ∈ O ↔ 0 ≤ v x)) (π : Kˣ) (hπ : v π = 1)
    (h4 : v 4 = 0) (he : v 11 = 1) :
    let W : WeierstrassCurve K := ⟨0, 5 / 4, 0, -2, -7⟩
    ¬∃ C : VariableChange K, ∃ M : WeierstrassCurve O,
      M.map O.subtype = C • W ∧ IsUnit M.Δ := by
  intro W
  obtain ⟨_, h, _, _⟩ :=
    MetaMathlibExt.good_reduction_threshold_for_the_conductor_one_twenty_one_curve
      O v hm hO π hπ h4 (by omega)
  intro q
  obtain ⟨k, hk⟩ := h.mp q
  omega

example : (11 + 1 : ℤ) - (1 + (Finset.univ.filter
    (fun P : ZMod 11 × ZMod 11 ↦ P.2 ^ 2 = P.1 ^ 3 + 2)).card) = 0 := by decide +kernel
