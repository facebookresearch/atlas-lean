/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.BradleyTerryIdentifiability

/-!
# Tests for Bradley–Terry identifiability

The responses are `Bool`, compared under the uniform law `coin`.

* With one prompt and the zero latent reward, every preference is `1/2` and the minimum loss is
  `log 2 / 2`.
* A reward that adds a constant to the latent one is a minimizer; the reward `1` on `true` and `0`
  on `false` is not one when the latent reward is `0`.
* With two prompts and `ρ` charging only `true`, a reward may be anything at the prompt `false`.
* With every prompt charged, the minimizers are the rewards equivalent to the latent one.
-/

namespace CSLibExtTest.MachineLearning.BradleyTerryIdentifiability

open Cslib.MachineLearning Real Finset

/-- The uniform law on `Bool`. -/
noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])

theorem coin_ne_zero (b : Bool) : coin b ≠ 0 := by simp [coin]

theorem coin_toReal (b : Bool) : (coin b).toReal = 1 / 2 := by simp [coin]

-- The minimum loss with one prompt and the zero latent reward is `log 2 / 2`.
example : bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry 0) 0 =
    log 2 / 2 := by
  rw [(bradleyTerryPopulationLoss_bradleyTerry_le (PMF.pure ()) (fun _ => coin) 0 0).2]
  simp [bradleyTerry_eq_sigmoid, coin_toReal]
  ring

-- Adding a constant at each prompt keeps a minimizer.
example (rs : Unit × Bool → ℝ) (c : ℝ) (r' : Unit × Bool → ℝ) :
    bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry rs)
        (fun z => rs z + c) ≤
      bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry rs) r' :=
  (bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff (PMF.pure ()) (fun _ => coin)
    (fun _ => coin_ne_zero) rs _).2 (fun _ _ => ⟨c, fun _ => by ring⟩) r'

/-- The reward `1` on `true` and `0` on `false`. -/
def tilt : Unit × Bool → ℝ := fun z => if z.2 then 1 else 0

-- A reward whose difference with the latent reward is not constant is not a minimizer.
example : ¬ ∀ r' : Unit × Bool → ℝ,
    bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry 0) tilt ≤
      bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry 0) r' := by
  rw [bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff (PMF.pure ()) (fun _ => coin)
    (fun _ => coin_ne_zero)]
  intro h
  obtain ⟨c, hc⟩ := h () (by simp)
  have h1 := hc true
  have h0 := hc false
  simp [tilt] at h1 h0
  linarith

-- A prompt that `ρ` does not charge does not constrain the reward.
example (rs : Bool × Bool → ℝ) (g : Bool → ℝ) (r' : Bool × Bool → ℝ) :
    bradleyTerryPopulationLoss (PMF.pure true) (fun _ => coin) (bradleyTerry rs)
        (fun z => if z.1 then rs z else g z.2) ≤
      bradleyTerryPopulationLoss (PMF.pure true) (fun _ => coin) (bradleyTerry rs) r' := by
  refine (bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff (PMF.pure true) (fun _ => coin)
    (fun _ => coin_ne_zero) rs _).2 (fun x hx => ⟨0, fun y => ?_⟩) r'
  have hx' : x = true := by
    by_contra h
    exact hx (by simp [PMF.pure_apply, h])
  subst hx'
  simp

-- With every prompt charged: the minimizers are the rewards equivalent to the latent one.
example (rs r : Unit × Bool → ℝ) :
    (∀ r' : Unit × Bool → ℝ,
      bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry rs) r ≤
        bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => coin) (bradleyTerry rs) r') ↔
      rewardSetoid Unit Bool r rs :=
  bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff_rewardSetoid (PMF.pure ())
    (fun _ => by simp) (fun _ => coin) (fun _ => coin_ne_zero) rs r

end CSLibExtTest.MachineLearning.BradleyTerryIdentifiability
