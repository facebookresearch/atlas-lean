/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.GammaMoments


/-!
# Gamma–Gompertz–Makeham frailty hazard

The individual and cohort survival and hazard functions for mean-one gamma frailty,
with the marginal hazard formula, moments, derivative signs, monotonicity, and limits.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116,
§2 (Eqs. 1–3) and §3 (Eqs. 4–5), https://doi.org/10.1016/j.tpb.2017.01.001.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace WantedExt.Biology.GammaGompertzMakehamWanted

/-- The hazard $\mu(x, z) = z a e^{b x} + c$ of an individual with lifetime-fixed frailty $z$ at
age $x$: the frailty multiplies the Gompertz term $a e^{b x}$, and $c$ is the age-independent
Makeham term. The definition takes all real $a$, $b$, $c$, $x$ and $z$; the source uses it for
ages $x \ge 0$ and gamma-distributed frailty $z > 0$.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116, §2
(Eq. 2), https://doi.org/10.1016/j.tpb.2017.01.001. -/
noncomputable def individualHazard (a b c x z : ℝ) : ℝ :=
  z * a * Real.exp (b * x) + c

/-- Individual survival from age zero, the exponential of minus cumulative hazard. -/
noncomputable def individualSurvival (a b c x z : ℝ) : ℝ :=
  Real.exp (-(z * (a / b * (Real.exp (b * x) - 1)) + c * x))

/-- Mean-one gamma frailty with variance `γ > 0`, using shape and rate `1 / γ`.
At `γ = 0`, all individuals have frailty one. -/
noncomputable def frailtyMeasure (γ : ℝ) : Measure ℝ :=
  if γ = 0 then Measure.dirac 1 else gammaMeasure (1 / γ) (1 / γ)

/-- Cohort survival, averaging the individual survival probabilities at age `x`. -/
noncomputable def cohortSurvival (a b c γ x : ℝ) : ℝ :=
  ∫ z, individualSurvival a b c x z ∂frailtyMeasure γ

/-- Cohort hazard, averaging individual hazards with survival weights. -/
noncomputable def marginalHazard (a b c γ x : ℝ) : ℝ :=
  (∫ z, individualHazard a b c x z * individualSurvival a b c x z ∂frailtyMeasure γ) /
    cohortSurvival a b c γ x

private lemma survival_factor (a b c x z : ℝ) :
    individualSurvival a b c x z =
      Real.exp (-(c * x)) * Real.exp (-(a / b * (Real.exp (b * x) - 1) * z)) := by
  rw [individualSurvival, ← Real.exp_add]
  congr 1
  ring

private lemma gamma_closed (a b c γ x : ℝ) (hγ : 0 < γ)
    (hs : 0 < 1 / γ + a / b * (Real.exp (b * x) - 1)) :
    Integrable (individualSurvival a b c x) (frailtyMeasure γ) ∧
    Integrable (fun z => individualHazard a b c x z * individualSurvival a b c x z)
      (frailtyMeasure γ) ∧
    0 < cohortSurvival a b c γ x ∧
    marginalHazard a b c γ x =
      a * Real.exp (b * x) / (1 + (a * γ / b) * (Real.exp (b * x) - 1)) + c ∧
    cohortSurvival a b c γ x =
      Real.exp (-(c * x)) *
        (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ (-(1 / γ)) := by
  let r : ℝ := 1 / γ
  let A : ℝ := a / b * (Real.exp (b * x) - 1)
  let s : ℝ := r + A
  let q : ℝ := r ^ r / s ^ r
  have hr : 0 < r := one_div_pos.mpr hγ
  have hs' : 0 < s := hs
  have hq : 0 < q := div_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hs' _)
  have h0 : Integrable (fun z : ℝ => Real.exp (-(A * z))) (gammaMeasure r r) := by
    simpa using integrable_pow_mul_exp_neg_mul_gammaMeasure hr hr hs' 0
  have h1 : Integrable (fun z : ℝ => z * Real.exp (-(A * z))) (gammaMeasure r r) := by
    simpa using integrable_pow_mul_exp_neg_mul_gammaMeasure hr hr hs' 1
  have i0 : (∫ z, Real.exp (-(A * z)) ∂gammaMeasure r r) = q := by
    simpa [q, s] using integral_pow_mul_exp_neg_mul_gammaMeasure hr hr hs' 0
  have i1 : (∫ z, z * Real.exp (-(A * z)) ∂gammaMeasure r r) = r / s * q := by
    rw [show (∫ z, z * Real.exp (-(A * z)) ∂gammaMeasure r r) =
      (∫ z, z ^ 1 * Real.exp (-(A * z)) ∂gammaMeasure r r) by simp,
      integral_pow_mul_exp_neg_mul_gammaMeasure hr hr hs' 1]
    simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
    rw [Real.rpow_add hs', Real.rpow_one]
    dsimp only [q]
    field_simp [hs'.ne', (Real.rpow_pos_of_pos hs' r).ne']
  have hf : frailtyMeasure γ = gammaMeasure r r := by
    simp [frailtyMeasure, hγ.ne', r]
  have hsurv : (individualSurvival a b c x) =
      fun z => Real.exp (-(c * x)) * Real.exp (-(A * z)) := by
    funext z
    exact survival_factor a b c x z
  have hweighted : (fun z => individualHazard a b c x z * individualSurvival a b c x z) =
      fun z => Real.exp (-(c * x)) *
        (a * Real.exp (b * x) * (z * Real.exp (-(A * z))) + c * Real.exp (-(A * z))) := by
    funext z
    rw [individualHazard, survival_factor]
    dsimp [A]
    ring
  have hcohort : cohortSurvival a b c γ x = Real.exp (-(c * x)) * q := by
    rw [cohortSurvival, hf, hsurv, integral_const_mul, i0]
  have hnum : (∫ z, individualHazard a b c x z * individualSurvival a b c x z
      ∂frailtyMeasure γ) =
      Real.exp (-(c * x)) * (a * Real.exp (b * x) * (r / s * q) + c * q) := by
    rw [hf, hweighted, integral_const_mul, integral_add (h1.const_mul _) (h0.const_mul _),
      integral_const_mul, integral_const_mul, i1, i0]
  have hden : 1 + (a * γ / b) * (Real.exp (b * x) - 1) = s / r := by
    dsimp [s, r, A]
    field_simp
  have hm : marginalHazard a b c γ x =
      a * Real.exp (b * x) / (1 + (a * γ / b) * (Real.exp (b * x) - 1)) + c := by
    rw [marginalHazard, hnum, hcohort, hden]
    field_simp [(Real.exp_pos (-(c * x))).ne', hq.ne', hr.ne', hs'.ne']
  have hp : q = (s / r) ^ (-r) := by
    rw [Real.rpow_neg (div_pos hs' hr).le, Real.div_rpow hs'.le hr.le]
    dsimp [q]
    rw [inv_div]
  refine ⟨by rw [hf, hsurv]; exact h0.const_mul _,
    by rw [hf, hweighted]; exact ((h1.const_mul _).add (h0.const_mul _)).const_mul _,
    by rw [hcohort]; exact mul_pos (Real.exp_pos _) hq, hm, ?_⟩
  rw [hcohort, hden, hp]

private lemma homogeneous_closed (a b c x : ℝ) :
    Integrable (individualSurvival a b c x) (frailtyMeasure 0) ∧
    Integrable (fun z => individualHazard a b c x z * individualSurvival a b c x z)
      (frailtyMeasure 0) ∧
    0 < cohortSurvival a b c 0 x ∧
    marginalHazard a b c 0 x = a * Real.exp (b * x) + c := by
  have hf : frailtyMeasure 0 = Measure.dirac 1 := by simp [frailtyMeasure]
  have hcohort : cohortSurvival a b c 0 x = individualSurvival a b c x 1 := by
    simp [cohortSurvival, hf]
  have hs : 0 < individualSurvival a b c x 1 := Real.exp_pos _
  refine ⟨by rw [hf]; apply integrable_dirac; exact eNorm_lt_top,
    by rw [hf]; apply integrable_dirac; exact eNorm_lt_top, by rw [hcohort]; exact hs, ?_⟩
  simp [marginalHazard, hf, hcohort, hs.ne', individualHazard]

private lemma rate_positive (a b γ x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hx : 0 ≤ x) :
    0 < 1 / γ + a / b * (Real.exp (b * x) - 1) := by
  have he : 0 ≤ Real.exp (b * x) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le hx))
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hγ) (mul_nonneg (div_pos ha hb).le he)

private lemma frailty_properties (γ : ℝ) (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (frailtyMeasure γ) ∧
    (∀ᵐ z ∂frailtyMeasure γ, 0 < z) ∧
    (∫ z, z ∂frailtyMeasure γ) = 1 ∧ variance id (frailtyMeasure γ) = γ := by
  rcases hγ.eq_or_lt with hzero | hpos
  · subst γ
    simp only [frailtyMeasure, ↓reduceIte]
    refine ⟨inferInstance, ?_, by simp, variance_dirac 1⟩
    exact (ae_dirac_iff (p := fun z : ℝ => 0 < z) measurableSet_Ioi).2 zero_lt_one
  · have hr : 0 < 1 / γ := one_div_pos.mpr hpos
    rw [frailtyMeasure, ite_eq_right hpos.ne']
    have hne : ∀ᵐ z ∂gammaMeasure (1 / γ) (1 / γ), z ≠ 0 := by
      rw [ae_iff]
      apply withDensity_absolutelyContinuous volume (gammaPDF (1 / γ) (1 / γ))
      simp
    refine ⟨isProbabilityMeasure_gammaMeasure hr hr, ?_, ?_, ?_⟩
    · filter_upwards [ae_nonneg_gammaMeasure (1 / γ) (1 / γ), hne] with z hz hne
      exact lt_of_le_of_ne hz hne.symm
    · rw [integral_id_gammaMeasure hr hr, div_self hr.ne']
    · rw [variance_id_gammaMeasure hr hr]
      field_simp

private lemma gamma_derivative (a b c γ x : ℝ) (hb : 0 < b) (hγ : 0 < γ)
    (hs : 0 < 1 / γ + a / b * (Real.exp (b * x) - 1)) :
    HasDerivAt (marginalHazard a b c γ)
      (a * Real.exp (b * x) * (b - a * γ) /
        (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2) x := by
  have hden : 0 < 1 + (a * γ / b) * (Real.exp (b * x) - 1) := by
    have he : 1 + (a * γ / b) * (Real.exp (b * x) - 1) =
        γ * (1 / γ + a / b * (Real.exp (b * x) - 1)) := by
      field_simp [hγ.ne', hb.ne']
    rw [he]
    exact mul_pos hγ hs
  have he : HasDerivAt (fun y : ℝ => Real.exp (b * y)) (Real.exp (b * x) * b) x :=
    by simpa using ((hasDerivAt_id x).const_mul b).exp
  have hd := ((he.sub_const 1).const_mul (a * γ / b)).const_add 1
  have hf := ((he.const_mul a).div hd hden.ne').add_const c
  have hformula : HasDerivAt
      (fun y => a * Real.exp (b * y) / (1 + (a * γ / b) * (Real.exp (b * y) - 1)) + c)
      (a * Real.exp (b * x) * (b - a * γ) /
        (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2) x := by
    convert hf using 1
    field_simp [hb.ne']
    ring
  apply hformula.congr_of_eventuallyEq
  have hlocal : ∀ᶠ y in 𝓝 x, 0 < 1 / γ + a / b * (Real.exp (b * y) - 1) :=
    continuousAt_const.eventually_lt (by fun_prop) hs
  filter_upwards [hlocal] with y hy
  exact (gamma_closed a b c γ y hγ hy).2.2.2.1

/-- **Gamma–Gompertz–Makeham marginal hazard.** For `a, b > 0`, `c ≥ 0` and `γ ≥ 0`,
mean-one frailty has variance `γ`. In shape–rate notation, gamma frailty has mean `κ / λ`
and variance `κ / λ²`; mean one forces `λ = κ` and variance `1 / λ`.
Survival-weighted averaging gives
`a exp(b x) / (1 + (a γ / b) (exp(b x) - 1)) + c`, starting at `a + c`.
For `γ > 0`, its derivative has the sign of `b - a γ`: it increases, is constant,
or decreases according as `b > a γ`, `b = a γ`, or `b < a γ`, and tends to `b / γ + c`.
For `γ = 0`, the homogeneous Gompertz–Makeham hazard tends to infinity.

The integral formulation records integrability and positive cohort survival as conclusions;
age-dependent claims are restricted to `x ≥ 0`. The gamma survival transform is the instance
of `ProbabilityTheory.lintegral_gammaPDF_mul_exp` at `a / b * (exp(b x) - 1)`.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116,
§2 (Eqs. 1–3) and §3 (Eqs. 4–5), https://doi.org/10.1016/j.tpb.2017.01.001. -/
public theorem gammaGompertzMakeham_marginalHazard (a b c γ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    (∀ (κ lam : ℝ), 0 < κ → 0 < lam →
      (∫ z, z ∂gammaMeasure κ lam) = κ / lam ∧
      variance id (gammaMeasure κ lam) = κ / lam ^ 2 ∧
      ((∫ z, z ∂gammaMeasure κ lam) = 1 →
        lam = κ ∧ variance id (gammaMeasure κ lam) = 1 / lam)) ∧
    IsProbabilityMeasure (frailtyMeasure γ) ∧
    (∀ᵐ z ∂frailtyMeasure γ, 0 < z) ∧
    (∫ z, z ∂frailtyMeasure γ) = 1 ∧
    variance id (frailtyMeasure γ) = γ ∧
    (∀ (x : ℝ), 0 ≤ x →
      Integrable (individualSurvival a b c x) (frailtyMeasure γ) ∧
      Integrable (fun z => individualHazard a b c x z * individualSurvival a b c x z)
        (frailtyMeasure γ) ∧
      0 < cohortSurvival a b c γ x ∧
      marginalHazard a b c γ x =
        a * Real.exp (b * x) / (1 + (a * γ / b) * (Real.exp (b * x) - 1)) + c) ∧
    marginalHazard a b c γ 0 = a + c ∧
    (0 < γ →
      (∀ (x : ℝ), 0 ≤ x →
        cohortSurvival a b c γ x =
          Real.exp (-(c * x)) *
            (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ (-(1 / γ))) ∧
      (∀ (x : ℝ), 0 ≤ x →
        HasDerivAt (marginalHazard a b c γ)
          (a * Real.exp (b * x) * (b - a * γ) /
            (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2) x ∧
        (0 < deriv (marginalHazard a b c γ) x ↔ a * γ < b) ∧
        (deriv (marginalHazard a b c γ) x = 0 ↔ b = a * γ) ∧
        (deriv (marginalHazard a b c γ) x < 0 ↔ b < a * γ)) ∧
      Tendsto (marginalHazard a b c γ) atTop (𝓝 (b / γ + c)) ∧
      (a * γ < b → StrictMonoOn (marginalHazard a b c γ) (Ici 0)) ∧
      (b = a * γ → ∀ (x : ℝ), 0 ≤ x → marginalHazard a b c γ x = a + c) ∧
      (b < a * γ → StrictAntiOn (marginalHazard a b c γ) (Ici 0))) ∧
    (γ = 0 →
      (∀ (x : ℝ), 0 ≤ x → marginalHazard a b c γ x = a * Real.exp (b * x) + c) ∧
      Tendsto (marginalHazard a b c γ) atTop atTop)
    := by
  have hmom : ∀ (κ lam : ℝ), 0 < κ → 0 < lam →
      (∫ z, z ∂gammaMeasure κ lam) = κ / lam ∧
      variance id (gammaMeasure κ lam) = κ / lam ^ 2 ∧
      ((∫ z, z ∂gammaMeasure κ lam) = 1 →
        lam = κ ∧ variance id (gammaMeasure κ lam) = 1 / lam) := by
    intro κ lam hκ hlam
    refine ⟨integral_id_gammaMeasure hκ hlam, variance_id_gammaMeasure hκ hlam, ?_⟩
    intro hmean
    rw [integral_id_gammaMeasure hκ hlam] at hmean
    have he : lam = κ := by
      simpa using ((div_eq_iff hlam.ne').mp hmean).symm
    refine ⟨he, ?_⟩
    rw [variance_id_gammaMeasure hκ hlam, he]
    field_simp
  obtain ⟨hprob, hpos, hmean, hvar⟩ := frailty_properties γ hγ
  have hage : ∀ (x : ℝ), 0 ≤ x →
      Integrable (individualSurvival a b c x) (frailtyMeasure γ) ∧
      Integrable (fun z => individualHazard a b c x z * individualSurvival a b c x z)
        (frailtyMeasure γ) ∧
      0 < cohortSurvival a b c γ x ∧
      marginalHazard a b c γ x =
        a * Real.exp (b * x) / (1 + (a * γ / b) * (Real.exp (b * x) - 1)) + c := by
    intro x hx
    rcases hγ.eq_or_lt with hzero | hγpos
    · subst γ
      simpa using homogeneous_closed a b c x
    · have h := gamma_closed a b c γ x hγpos (rate_positive a b γ x ha hb hγpos hx)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hinit : marginalHazard a b c γ 0 = a + c := by
    simpa using (hage 0 le_rfl).2.2.2
  refine ⟨hmom, hprob, hpos, hmean, hvar, hage, hinit, ?_, ?_⟩
  · intro hγpos
    have hcalc : ∀ (x : ℝ), 0 ≤ x →
        HasDerivAt (marginalHazard a b c γ)
          (a * Real.exp (b * x) * (b - a * γ) /
            (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2) x ∧
        (0 < deriv (marginalHazard a b c γ) x ↔ a * γ < b) ∧
        (deriv (marginalHazard a b c γ) x = 0 ↔ b = a * γ) ∧
        (deriv (marginalHazard a b c γ) x < 0 ↔ b < a * γ) := by
      intro x hx
      have hd := gamma_derivative a b c γ x hb hγpos (rate_positive a b γ x ha hb hγpos hx)
      have he : 1 ≤ Real.exp (b * x) := Real.one_le_exp (mul_nonneg hb.le hx)
      have hden : 0 < 1 + (a * γ / b) * (Real.exp (b * x) - 1) := by
        have hprod : 0 ≤ (a * γ / b) * (Real.exp (b * x) - 1) :=
          mul_nonneg (div_pos (mul_pos ha hγpos) hb).le (sub_nonneg.mpr he)
        linarith
      have hsq : 0 < (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2 :=
        sq_pos_of_pos hden
      have hnum : 0 < a * Real.exp (b * x) := mul_pos ha (Real.exp_pos _)
      refine ⟨hd, ?_, ?_, ?_⟩
      · rw [hd.deriv, div_pos_iff_of_pos_right hsq, mul_pos_iff_of_pos_left hnum, sub_pos]
      · rw [hd.deriv]
        simp [hnum.ne', hsq.ne', sub_eq_zero]
      · rw [hd.deriv, div_lt_iff₀ hsq, zero_mul, ← mul_zero (a * Real.exp (b * x)),
          mul_lt_mul_iff_right₀ hnum, sub_neg]
    have hlimit : Tendsto (marginalHazard a b c γ) atTop (𝓝 (b / γ + c)) := by
      let k : ℝ := a * γ / b
      have hk : 0 < k := div_pos (mul_pos ha hγpos) hb
      have he : Tendsto (fun x : ℝ => Real.exp (-(b * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
      have hd : Tendsto (fun x : ℝ => Real.exp (-(b * x)) + k * (1 - Real.exp (-(b * x))))
          atTop (𝓝 k) := by
        simpa using he.add (((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul k)
      have ht : Tendsto
          (fun x : ℝ => a / (Real.exp (-(b * x)) + k * (1 - Real.exp (-(b * x)))) + c)
          atTop (𝓝 (b / γ + c)) := by
        have heq : a / k + c = b / γ + c := by
          dsimp [k]
          field_simp
        rw [← heq]
        exact (tendsto_const_nhds.div hd hk.ne').add_const c
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [(hage x hx).2.2.2, Real.exp_neg]
      dsimp [k]
      field_simp [(Real.exp_pos (b * x)).ne']
    have hcont : ContinuousOn (marginalHazard a b c γ) (Ici 0) := by
      intro x hx
      exact ((hcalc x hx).1.continuousAt).continuousWithinAt
    refine ⟨?_, hcalc, hlimit, ?_, ?_, ?_⟩
    · intro x hx
      exact (gamma_closed a b c γ x hγpos (rate_positive a b γ x ha hb hγpos hx)).2.2.2.2
    · intro hinc
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
      intro x hx
      exact ((hcalc x (interior_subset hx)).2.1).2 hinc
    · intro hconst x hx
      rw [(hage x hx).2.2.2]
      have hden : 1 + (a * γ / b) * (Real.exp (b * x) - 1) = Real.exp (b * x) := by
        rw [← hconst, div_self hb.ne']
        ring
      rw [hden, mul_div_cancel_right₀ a (Real.exp_pos _).ne']
    · intro hdec
      apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont
      intro x hx
      exact ((hcalc x (interior_subset hx)).2.2.2).2 hdec
  · intro hzero
    subst γ
    refine ⟨fun x _ => (homogeneous_closed a b c x).2.2.2, ?_⟩
    have he : Tendsto (fun x : ℝ => a * Real.exp (b * x)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).const_mul_atTop ha
    apply (tendsto_atTop_add_const_right atTop c he).congr'
    exact Filter.Eventually.of_forall fun x => (homogeneous_closed a b c x).2.2.2.symm


end WantedExt.Biology.GammaGompertzMakehamWanted
