/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexInghamTauberian

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.OverpartitionMexInghamTauberian

open Asymptotics Filter Set Topology

-- The ratio of coefficients converges to the ratio of the leading radial constants.
example (a b : ℕ → ℝ) (A B : ℂ → ℂ) (α γ β C : ℝ) (hγ : γ ≠ 0) (hC : 0 < C)
    (ha : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hb : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (b n : ℂ) * q ^ n) (B q))
    (hra : ∀ q : ℂ, 1 < ‖q‖ → ¬Summable (fun n => (a n : ℂ) * q ^ n))
    (hrb : ∀ q : ℂ, 1 < ‖q‖ → ¬Summable (fun n => (b n : ℂ) * q ^ n))
    (hna : ∀ n, 0 ≤ a n) (hnb : ∀ n, 0 ≤ b n) (hma : Monotone a) (hmb : Monotone b)
    (hAa : IsEquivalent (𝓝[>] 0) (fun t : ℝ => A (Real.exp (-t)))
      (fun t : ℝ => ((α * t ^ β * Real.exp (C / t) : ℝ) : ℂ)))
    (hBa : IsEquivalent (𝓝[>] 0) (fun t : ℝ => B (Real.exp (-t)))
      (fun t : ℝ => ((γ * t ^ β * Real.exp (C / t) : ℝ) : ℂ)))
    (hAc : ∀ Δ : ℝ, 0 < Δ → IsBigO (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ => A (Complex.exp (-z)))
      (fun z : ℂ => ((‖z‖ ^ β * Real.exp (C / ‖z‖) : ℝ) : ℂ)))
    (hBc : ∀ Δ : ℝ, 0 < Δ → IsBigO (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ => B (Complex.exp (-z)))
      (fun z : ℂ => ((‖z‖ ^ β * Real.exp (C / ‖z‖) : ℝ) : ℂ))) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (α / γ)) := by
  have h₁ := MetaMathlibExt.ingham_tauberian a A α β C ha hra hna hma hC hAa hAc
  have h₂ := MetaMathlibExt.ingham_tauberian b B γ β C hb hrb hnb hmb hC hBa hBc
  apply (h₁.div h₂).symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  apply (div_eq_div_iff hγ ?_).2
  · ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hγ (by positivity))
        (Real.rpow_pos_of_pos hC _).ne') (Real.rpow_pos_of_pos hn' _).ne') (Real.exp_pos _).ne'

end MathlibExtTest.Combinatorics.Enumerative.Partition.OverpartitionMexInghamTauberian
