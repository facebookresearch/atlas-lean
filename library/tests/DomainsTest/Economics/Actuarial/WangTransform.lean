/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.WangTransform
import MathlibExt.Probability.Distributions.GaussianCdf

/-! # Tests for the Wang transform -/

open MeasureTheory ProbabilityTheory MathlibExt.Economics.WangTransformWanted

-- The standard normal distribution function, as a distribution function.
private theorem isDistributionFunction_cdf_gaussianReal :
    IsDistributionFunction (cdf (gaussianReal 0 1)) :=
  ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩

-- With market price of risk `λ = 0`, the Wang transform leaves every distribution function as it
-- is: at a value in `(0, 1)` it reads the value back through the standard normal quantile.
example (F : StieltjesFunction ℝ) (hF : IsDistributionFunction F) (x : ℝ) :
    (wangTransform F hF 0).1.1 x = F x := by
  obtain ⟨-, h0, h1, hy, -⟩ := (wangTransform F hF 0).2
  rcases (hF.nonneg x).eq_or_lt with hx0 | hx0
  · rw [h0 x hx0.symm, ← hx0]
  rcases (hF.le_one x).eq_or_lt with hx1 | hx1
  · rw [h1 x hx1, hx1]
  have hq := cdf_cdfQuantile_eq_of_continuous (gaussianReal 0 1)
    (continuous_cdf_gaussianReal 0 one_ne_zero) ⟨hx0, hx1⟩
  rw [hy x _ hq, add_zero]
  exact hq

-- The Wang transform of the standard normal law shifts it: `F*(x) = Φ(x + λ)`.
example (lam x : ℝ) :
    (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).1.1 x =
      BerryEsseenModel.normalCDF (x + lam) :=
  (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).2.2.2.2.1 x x rfl

-- Its liability form transforms the survival function `1 - Φ(x) = Φ(-x)` into `Φ(-x + λ)`.
example (lam x : ℝ) :
    (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).1.2.1 x =
      BerryEsseenModel.normalCDF (-x + lam) :=
  (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).2.2.2.2.2.2.2.1 x (-x)
    (cdf_gaussianReal_neg x)

-- For a standard normal asset value, the transformed law is `N(-λ, 1)`, so the risk-adjusted value
-- with discount factor `D` is `D * (-λ)`.
example (lam D : ℝ) :
    (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).1.2.2 D = D * (-lam) := by
  obtain ⟨-, -, -, hy, -, -, -, hv⟩ :=
    (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).2
  have hF : (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).1.1 =
      cdf (gaussianReal (-lam) 1) := by
    ext x
    rw [hy x x rfl, cdf_gaussianReal_eq_std (-lam) x one_ne_zero]
    simp [BerryEsseenModel.normalCDF, sub_neg_eq_add]
  have hm : (wangTransform _ isDistributionFunction_cdf_gaussianReal lam).1.1.measure =
      gaussianReal (-lam) 1 := by
    rw [hF, measure_cdf]
  have hi : Integrable (fun x : ℝ => x) (gaussianReal (-lam) 1) :=
    memLp_one_iff_integrable.mp (by exact_mod_cast memLp_id_gaussianReal (μ := -lam) (v := 1) 1)
  rw [hv D (hm ▸ hi), hm, integral_id_gaussianReal]
