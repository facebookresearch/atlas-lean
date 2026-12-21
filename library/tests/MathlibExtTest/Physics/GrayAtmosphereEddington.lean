/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.GrayAtmosphereEddington
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for the temperature of a gray atmosphere in the Eddington approximation

The Eddington solution $H = 1$, $K(\tau) = \tau + 2/3$, $J = S = 3\tau + 2$ satisfies the
hypotheses, and the theorem recovers its constant flux. The surface value
$2^{-1/4}\,T_{\mathrm{eff}}$ rounds to the value $0.841\,T_{\mathrm{eff}}$ that the source gives.

Source: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020), Lecture 05, slides 9 and 10.
-/

namespace MathlibExtTest.Physics.GrayAtmosphereEddington

open Set WantedExt.Physics

-- The Eddington solution with unit flux: `H = 1`, `K τ = τ + 2 / 3` and `J τ = S τ = 3 * τ + 2`
-- satisfy the hypotheses, and the constant flux the theorem produces is `1`.
example : ∃ H₀ : ℝ, H₀ = 1 ∧ ∀ τ ∈ Ici (0 : ℝ), 3 * τ + 2 = 3 * H₀ * (τ + 2 / 3) := by
  obtain ⟨H₀, hH, hJ, -⟩ := grayAtmosphere_eddington (fun τ => 3 * τ + 2) (fun _ => 1)
    (fun τ => τ + 2 / 3) (fun τ => 3 * τ + 2) (by fun_prop) contDiffOn_const (by fun_prop)
    (by fun_prop)
    (fun τ _ => by simp)
    (fun τ hτ => ((hasDerivAt_id' τ).add_const (2 / 3)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 τ hτ))
    (fun _ _ => rfl) (fun τ _ => by ring) (by norm_num)
  exact ⟨H₀, (hH 0 self_mem_Ici).symm, hJ⟩

-- The exact surface value `2 ^ (-1 / 4) * Teff` rounds to the source's `0.841 * Teff`.
example : (0.8408 : ℝ) < (2 : ℝ) ^ (-1 / 4 : ℝ) ∧ (2 : ℝ) ^ (-1 / 4 : ℝ) < 0.8409 := by
  have hx : 0 < (2 : ℝ) ^ (-1 / 4 : ℝ) := by positivity
  have h4 : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  constructor
  · exact lt_of_pow_lt_pow_left₀ 4 hx.le (by rw [h4]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h4]; norm_num)

end MathlibExtTest.Physics.GrayAtmosphereEddington
