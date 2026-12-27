/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Revelle factor from carbonate alkalinity

The reduced seawater model uses just bicarbonate and carbonate in its two balances.
Dissolved CO₂ still determines the response to a change in inorganic carbon.
-/

namespace EarthScience

/-- **Carbonate-alkalinity approximation of the Revelle buffer factor.** Fix positive
dissociation constants `K₁, K₂` and carbonate alkalinity `A`. The dissolved inorganic carbon
concentration `C` satisfies `A / 2 < C < A`, so `C > 0` and `x = C / A` lies in `(1/2, 1)`.

Use this approximation when water self-ionization contributes negligibly to alkalinity and
the dissolved CO₂ pool is a small fraction of `C`. Keep only bicarbonate `b` and carbonate
`c` in the balances `C = b + c` and `A = b + 2c`. Then `b = 2C - A` and `c = A - C` are
positive. On the same concentration scale, mass action gives dissolved CO₂ including
carbonic acid as `q(C) = (K₂ / K₁) b² / c`.

The returned value `R = C (3A - 2C) / ((2C - A) (A - C))` is the derivative of
`t ↦ log(q(exp t))` at `log C`. Only the carbon concentration varies. This is the
sensitivity within the reduced model.

Sources:
- [J. L. Sarmiento and N. Gruber, *Ocean Biogeochemical Dynamics* (pp. 400–402,
(10.2.1), (10.2.9)–(10.2.10), and p. 435, (10.4.3))][sarmiento2006ocean] for the carbonate
and pressure approximations and the factor. The authors restate (8.3.3) and (8.3.16).
- [R. E. Zeebe and D. Wolf-Gladrow,
*CO₂ in Seawater: Equilibrium, Kinetics, Isotopes* (§1.1, pp. 2–4, (1.1.1), (1.1.5)–(1.1.8),
and §1.5, pp. 67, 73–74, (1.5.68), (1.5.89))][zeebe2001seawater] for the concentration
convention, balances and sensitivity at fixed total alkalinity. Here carbonate alkalinity
stands in for total alkalinity. -/
@[expose] public noncomputable def revelleCarbonateApproximation (K₁ K₂ A C : ℝ)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hlo : A / 2 < C) (hhi : C < A) :
    {R : ℝ // C / A ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      HasDerivAt (fun t => Real.log (K₂ / K₁ * (2 * Real.exp t - A) ^ 2 / (A - Real.exp t)))
        R (Real.log C)} := by
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hb : 0 < 2 * C - A := by linarith
  have hc : 0 < A - C := sub_pos.mpr hhi
  refine ⟨C * (3 * A - 2 * C) / ((2 * C - A) * (A - C)), ?_, ?_⟩
  · exact ⟨(lt_div_iff₀ hA).2 (by linarith), (div_lt_one hA).2 hhi⟩
  have he : HasDerivAt Real.exp C (Real.log C) := by
    simpa only [Real.exp_log hC] using Real.hasDerivAt_exp (Real.log C)
  have hs := ((he.const_mul 2).sub_const A).pow 2
  have hq := (hs.const_mul (K₂ / K₁)).fun_div (he.const_sub A)
    (by simpa only [Real.exp_log hC] using hc.ne')
  have hpos := div_pos (mul_pos (div_pos h₂ h₁) (pow_pos hb 2)) hc
  have hd := hq.log (by simpa only [Pi.pow_apply, Real.exp_log hC] using hpos.ne')
  norm_num [Pi.pow_apply, Real.exp_log hC] at hd
  convert hd using 1
  field_simp
  ring

end EarthScience
