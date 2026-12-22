/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PricedWardropEfficiency
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for priced Wardrop equilibria and the efficiency of Pigovian and monopoly prices

One link with latency `ℓ(t) = t`, reservation utility `R = 1` and demand `d = 1`:

* the potential at zero price is `x² / 2 - x`;
* the social surplus `x (1 - x)` is largest at `x = 1/2`, so the Pigovian price
  `1/2 · ℓ'(1/2) = 1/2` makes `x = 1/2` a priced Wardrop equilibrium;
* the flow at any monopoly equilibrium is that social optimum, `x = 1/2`.
-/

namespace MathlibExtTest.GameTheory.PricedWardropEfficiency

open MathlibExt.GameTheory.SelfishRouting Finset

example (x : Fin 1 → ℝ) :
    pricedPotential (fun _ : Fin 1 => fun t => t) (fun _ => 0) 1 x = x 0 ^ 2 / 2 - x 0 := by
  simp [pricedPotential, integral_id]

-- The social surplus of one link with `ℓ(t) = t` and `R = 1` is largest at `1/2`.
private theorem isMaxOn_half :
    IsMaxOn (pricedSocialSurplus (fun _ : Fin 1 => fun t => t) 1) (pricedFeasible 1)
      (fun _ => 1 / 2) := by
  refine isMaxOn_iff.2 fun y _ => ?_
  simp only [pricedSocialSurplus, Fin.sum_univ_one]
  nlinarith [sq_nonneg (y 0 - 1 / 2)]

example : IsPricedWardrop (fun _ : Fin 1 => fun t => t) (fun _ => 1 / 2) 1 1 (fun _ => 1 / 2) := by
  have h := (exists_isPricedWardrop_and_efficiency (fun _ : Fin 1 => fun t => t) 1 1 zero_le_one
    (fun _ => continuousOn_id) (fun _ => monotone_id.monotoneOn _)).2.1
    (fun _ _ _ => differentiableAt_id) (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩
    isMaxOn_half
  simpa using h

example (pM xM : Fin 1 → ℝ)
    (hM : IsPricedWardrop (fun _ : Fin 1 => fun t => t) pM 1 1 xM)
    (hbest : ∀ p x, IsPricedWardrop (fun _ : Fin 1 => fun t => t) p 1 1 x →
      pricedProviderProfit p x ≤ pricedProviderProfit pM xM) :
    xM 0 = 1 / 2 := by
  obtain ⟨-, hmax, -⟩ := (exists_isPricedWardrop_and_efficiency (fun _ : Fin 1 => fun t => t) 1 1
    zero_le_one (fun _ => continuousOn_id) (fun _ => monotone_id.monotoneOn _)).2.2 pM xM hM hbest
  have h := isMaxOn_iff.1 hmax (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩
  simp only [pricedSocialSurplus, Fin.sum_univ_one] at h
  nlinarith [sq_nonneg (xM 0 - 1 / 2)]

end MathlibExtTest.GameTheory.PricedWardropEfficiency
