/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gamma law fitted to a mean and variance

For a positive target mean $m$ and positive target variance $v$, the gamma law with shape
$m^2/v$ and rate $m/v$ is a probability law with exactly these moments. No other positive
shape and rate have those moments. Equivalently, the fitted law is the law of $cY$, where
$c=v/(2m)$ and $Y$ has the chi-square law with $f=2m^2/v$ real degrees of freedom (the gamma
law with shape $f/2$ and rate $1/2$). This is the moment-matching step of Brown's approximation;
the results do not guarantee tail accuracy for any law being approximated.

## References

* NIST/SEMATECH e-Handbook of Statistical Methods, §1.3.6.6.11, *Gamma Distribution*,
  method of moments for the two-parameter gamma law.
* M. B. Brown, *A Method for Combining Non-Independent, One-Sided Tests of Significance*,
  Biometrics 31 (1975), 987–992, doi:10.2307/2529826 (application).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- **Gamma law fitted by moments.** For target mean $m>0$ and target variance $v>0$,
`gammaMeasureOfMoments m v` is the real gamma law with shape $m^2/v$ and rate $m/v$.
The definition is total, but the probability-law and moment statements require positive inputs.
The two-parameter fit is the one in the NIST/SEMATECH e-Handbook, §1.3.6.6.11, with rate the
reciprocal of its scale parameter. -/
noncomputable def gammaMeasureOfMoments (m v : ℝ) : Measure ℝ :=
  gammaMeasure (m ^ 2 / v) (m / v)

/-- For a positive target mean $m$ and positive target variance $v$, the gamma law of shape
$m^2/v$ and rate $m/v$ is a probability measure. -/
theorem isProbabilityMeasure_gammaMeasureOfMoments {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    IsProbabilityMeasure (gammaMeasureOfMoments m v) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

/-- For positive target mean $m$ and variance $v$, the mean of the gamma law with shape
$m^2/v$ and rate $m/v$ is $m$. -/
theorem integral_id_gammaMeasureOfMoments {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    ∫ x, x ∂gammaMeasureOfMoments m v = m := by
  have ha : 0 < m ^ 2 / v := by positivity
  have hr : 0 < m / v := by positivity
  rw [gammaMeasureOfMoments, integral_id_gammaMeasure ha hr]
  field_simp [hm.ne', hv.ne']

/-- For positive target mean $m$ and variance $v$, the variance of the gamma law with shape
$m^2/v$ and rate $m/v$ is $v$. -/
theorem variance_id_gammaMeasureOfMoments {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    variance id (gammaMeasureOfMoments m v) = v := by
  have ha : 0 < m ^ 2 / v := by positivity
  have hr : 0 < m / v := by positivity
  rw [gammaMeasureOfMoments, variance_id_gammaMeasure ha hr]
  field_simp [hm.ne', hv.ne']

/-- **Identification of the gamma parameters by moments.** For a real gamma law with shape
$a>0$ and rate $r>0$ and targets $m>0$, $v>0$, the mean is $m$ and the variance is $v$ if and
only if $a=m^2/v$ and $r=m/v$. This identifies the parameters only within the gamma family. -/
theorem gammaMeasure_mean_variance_eq_iff {a r m v : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hm : 0 < m) (hv : 0 < v) :
    ((∫ x, x ∂gammaMeasure a r) = m ∧ variance id (gammaMeasure a r) = v) ↔
      a = m ^ 2 / v ∧ r = m / v := by
  constructor
  · rw [integral_id_gammaMeasure ha hr, variance_id_gammaMeasure ha hr]
    rintro ⟨hmean, hvar⟩
    have hmr := (div_eq_iff hr.ne').mp hmean
    have hvr := (div_eq_iff (pow_ne_zero 2 hr.ne')).mp hvar
    have hrate : r = m / v := (eq_div_iff hv.ne').mpr <| by
      apply mul_right_cancel₀ hr.ne'
      calc
        r * v * r = v * r ^ 2 := by ring
        _ = a := hvr.symm
        _ = m * r := hmr
    refine ⟨?_, hrate⟩
    rw [hmr, hrate]
    ring
  · rintro ⟨rfl, rfl⟩
    exact ⟨integral_id_gammaMeasureOfMoments hm hv, variance_id_gammaMeasureOfMoments hm hv⟩

/-- **Scaled chi-square representation of the gamma moment fit.** For positive target mean
$m$ and variance $v$, set $c=v/(2m)$ and $f=2m^2/v$. If $Y$ has the chi-square law with real
$f$ degrees of freedom, meaning the gamma law with shape $f/2$ and rate $1/2$, the law of $cY$
is the gamma law of shape $m^2/v$ and rate $m/v$. In particular, $f$ need not be an integer.
This is an equality for the fitted law, not for an arbitrary statistic with those moments. -/
theorem gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments {m v : ℝ}
    (hm : 0 < m) (hv : 0 < v) :
    (gammaMeasure ((2 * m ^ 2 / v) / 2) (1 / 2)).map (fun x => (v / (2 * m)) * x) =
      gammaMeasureOfMoments m v := by
  have ha : 0 < (2 * m ^ 2 / v) / 2 := by positivity
  have hc : 0 < v / (2 * m) := by positivity
  rw [gammaMeasure_map_const_mul ha (by positivity) hc, gammaMeasureOfMoments]
  congr 1 <;> field_simp [hm.ne', hv.ne']

end ProbabilityTheory
