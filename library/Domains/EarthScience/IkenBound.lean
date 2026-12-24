/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Iken's bound on basal drag with cavitation

The gap between ice and bed is periodic. Its slope contributes no net drag: on contact the
slope vanishes almost everywhere, and in cavities the pressure is constant. The remaining
integral weights the bed slope by the pressure above a uniform baseline.
-/

open Filter MeasureTheory Set

namespace WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted

noncomputable section

/-- Overburden pressure from the normal pressure $P$ over one period $\ell$:
$p_i = \frac{1}{\ell} \int_0^\ell P(x)\,dx$.
The interval integral is oriented from $0$ to $\ell$. The average is zero if $\ell = 0$
or if $P$ is not interval-integrable between these endpoints. -/
@[expose] public def overburdenPressure (ℓ : ℝ) (P : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x

/-- Mean basal drag from normal pressure $P$ and lower ice surface $s$ over one period $\ell$:
$\tau_b = \frac{1}{\ell} \int_0^\ell P(x)\,s'(x)\,dx$.
The interval integral is oriented from $0$ to $\ell$. Lean's `deriv s x` gives $s'(x)$ and
is zero wherever $s$ is not differentiable. The average is zero if $\ell = 0$ or if the
product $P s'$ is not interval-integrable between these endpoints. -/
@[expose] public def meanBasalDrag (ℓ : ℝ) (P s : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x * deriv s x

/-- **Iken's bound on basal drag with cavitation.**
Let $\ell > 0$ and $p_w \in \mathbb{R}$, and let $b, s, P : \mathbb{R} \to \mathbb{R}$ be the bed,
the lower ice surface and the normal pressure, with $b$ and $s$ Lipschitz and $\ell$-periodic,
$b \le s$, $P \ge 0$ and integrable on $[0, \ell]$, $P = p_w$ wherever $b < s$, and $P \ge p_w$
wherever $s = b$. Let $\tan\beta_{\max}$ be the essential supremum of $b'$ over $\mathbb{R}$, and
assume $\tan\beta_{\max} > 0$. Put $p_i = \frac{1}{\ell}\int_0^\ell P$ and $N = p_i - p_w$, and
assume $N \ge 0$. Then the mean basal drag $\tau_b = \frac{1}{\ell}\int_0^\ell P\,s'$ satisfies
$\tau_b \le N\tan\beta_{\max}$.

Sources:
- A. Iken, The effect of the subglacial water pressure on the sliding velocity of a glacier in an
  idealized numerical model, *Journal of Glaciology* 27 (1981), no. 97, pp. 407-421,
  [DOI:10.3189/s0022143000011448](https://doi.org/10.3189/s0022143000011448), at the derivation of
  the upper bound on the basal shear stress of a glacier sliding over a bed with water-filled
  cavities, the effective pressure times the tangent of the steepest stoss-side bed slope, for the
  bound $\tau_b\leq N\tan\beta_{\max}$ (not read; unverified).
- C. Schoof, The effect of cavitation on glacier sliding, *Proceedings of the Royal Society A*
  461 (2005), no. 2055, pp. 609-627,
  [DOI:10.1098/rspa.2004.1350](https://doi.org/10.1098/rspa.2004.1350), at the formulation of
  steady frictionless sliding with cavitation over a periodic bed and the section proving that
  the steady drag obeys Iken's bound at every sliding speed, for the setup, the bound and the
  last sentence (not read; unverified). -/
public theorem iken_bound_subglacial_basal_cavitation
    (ℓ pw tanβmax : ℝ) (b s P : ℝ → ℝ)
    (hℓ : 0 < ℓ)
    (hb : ∃ K, LipschitzWith K b) (hs : ∃ K, LipschitzWith K s)
    (hbper : Function.Periodic b ℓ) (hsper : Function.Periodic s ℓ)
    (hsb : ∀ x : ℝ, b x ≤ s x)
    (htan : tanβmax = essSup (deriv b) volume) (htan_pos : 0 < tanβmax)
    (hPint : IntervalIntegrable P volume 0 ℓ)
    (hPnonneg : ∀ x : ℝ, 0 ≤ P x)
    (hcavity : ∀ x : ℝ, b x < s x → P x = pw)
    (hcontact : ∀ x : ℝ, s x = b x → pw ≤ P x)
    (hN : 0 ≤ overburdenPressure ℓ P - pw) :
    meanBasalDrag ℓ P s ≤ (overburdenPressure ℓ P - pw) * tanβmax := by
  obtain ⟨K, hb⟩ := hb
  obtain ⟨_, hs⟩ := hs
  have bac : AbsolutelyContinuousOnInterval b 0 ℓ :=
    hb.lipschitzOnWith.absolutelyContinuousOnInterval
  have sac : AbsolutelyContinuousOnInterval s 0 ℓ :=
    hs.lipschitzOnWith.absolutelyContinuousOnInterval
  have hbound (x : ℝ) : ‖deriv b x‖ ≤ (K : ℝ) := norm_deriv_le_of_lipschitz hb
  have hPb : IntervalIntegrable (fun x => P x * deriv b x) volume 0 ℓ :=
    intervalIntegrable_iff.mpr <| hPint.def'.integrable.mul_bdd
      bac.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc (ae_of_all _ hbound)
  -- The pressure acting on the gap slope can be replaced everywhere by the water pressure.
  have hbed : (∫ x in (0 : ℝ)..ℓ, P x * deriv s x) = ∫ x in (0 : ℝ)..ℓ, P x * deriv b x := by
    calc
      _ = ∫ x in (0 : ℝ)..ℓ, P x * deriv b x + pw * deriv (s - b) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [sac.ae_differentiableAt, bac.ae_differentiableAt] with x ds db hx
        have hx' := uIoc_subset_uIcc hx
        have heq : pw * deriv (s - b) x = P x * deriv (s - b) x := by
          rcases (hsb x).lt_or_eq with h | h
          · rw [hcavity x h]
          · have hmin : IsLocalMin (s - b) x := Eventually.of_forall fun y => by
              simp [h, le_sub_iff_add_le, hsb y]
            rw [hmin.deriv_eq_zero, mul_zero, mul_zero]
        rw [heq, deriv_sub (ds hx') (db hx'), ← mul_add, add_sub_cancel]
      _ = _ := by
        rw [intervalIntegral.integral_add hPb ((sac.sub bac).intervalIntegrable_deriv.const_mul pw),
          intervalIntegral.integral_const_mul, (sac.sub bac).integral_deriv_eq_sub]
        simp [hsper.eq, hbper.eq]
  -- Both zero and the water pressure are lower bounds, even if `pw` is negative.
  let q := max 0 pw
  have hq (x : ℝ) : q ≤ P x := by
    refine max_le (hPnonneg x) ?_
    rcases (hsb x).lt_or_eq with h | h
    · exact (hcavity x h).ge
    · exact hcontact x h.symm
  have hslope : ∀ᵐ x, deriv b x ≤ essSup (deriv b) volume :=
    ae_le_essSup (isBoundedUnder_of_eventually_le (a := (K : ℝ)) <|
      ae_of_all _ fun x => (le_abs_self _).trans (by simpa using hbound x))
  have hbaseline := bac.intervalIntegrable_deriv.const_mul q
  have hconst : IntervalIntegrable (fun _ => q) volume 0 ℓ := intervalIntegrable_const
  calc
    meanBasalDrag ℓ P s = (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x * deriv b x - q * deriv b x := by
      rw [meanBasalDrag, hbed, intervalIntegral.integral_sub hPb hbaseline,
        intervalIntegral.integral_const_mul, bac.integral_deriv_eq_sub, hbper.eq]
      simp
    _ ≤ (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, (P x - q) * essSup (deriv b) volume := by
      apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hℓ).le
      apply intervalIntegral.integral_mono_ae hℓ.le (hPb.sub hbaseline)
        ((hPint.sub hconst).mul_const _)
      filter_upwards [hslope] with x hx
      have hpq : 0 ≤ P x - q := by simp [le_sub_iff_add_le, hq x]
      rw [mul_comm (P x), mul_comm q, ← mul_sub, mul_comm (P x - q)]
      exact mul_le_mul_of_nonneg_right hx hpq
    _ = (overburdenPressure ℓ P - q) * essSup (deriv b) volume := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hPint hconst,
        intervalIntegral.integral_const, ← mul_assoc, mul_sub, overburdenPressure, one_div]
      simp [smul_eq_mul, inv_mul_cancel_left₀ hℓ.ne']
    _ ≤ _ := by
      refine mul_le_mul ?_ htan.ge (htan ▸ htan_pos.le) hN
      gcongr
      exact le_max_right 0 pw

end

end WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted
