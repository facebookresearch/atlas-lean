/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.Tactic.Linarith

/-!
# Squared risk of estimating the largest Gaussian mean
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InformationTheory

private lemma max_error_sq_le_coordinate {ι : Type*} [Finite ι] [Nonempty ι]
    (θ z : ι → ℝ) :
    ∃ i, ((⨆ j, θ j + z j) - (⨆ j, θ j)) ^ 2 ≤ z i ^ 2 := by
  classical
  let e := (⨆ j, θ j + z j) - (⨆ j, θ j)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => θ j + z j)
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hu : e ≤ z i := by
    have hθ : θ i ≤ ⨆ l, θ l := le_ciSup (Set.finite_range θ).bddAbove i
    dsimp only [e]
    linarith only [hi, hθ]
  have hl : z j ≤ e := by
    have hx : θ j + z j ≤ ⨆ l, θ l + z l :=
      le_ciSup (Set.finite_range (fun l => θ l + z l)).bddAbove j
    dsimp only [e]
    linarith only [hj, hx]
  by_cases he : 0 ≤ e
  · refine ⟨i, ?_⟩
    change e ^ 2 ≤ z i ^ 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ z i + e by linarith)]
  · refine ⟨j, ?_⟩
    change e ^ 2 ≤ z j ^ 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ -(z j + e) by linarith)]

/-- **Squared risk of the observed maximum as an estimator of the largest mean.**

On a nonempty finite set of $d$ coordinates, observe $X_i=\theta_i+Z_i$,
where each noise coordinate has standard normal law. For every $0<t<1/2$,
the squared error of $\max_i X_i$ for $\max_i\theta_i$ is integrable and
has expectation at most $t^{-1}\log(d/\sqrt{1-2t})$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.14(a), (VI.20), p. 666, asks for an order upper
bound using the maximum in the identity-covariance Gaussian model. The finite bound with
arbitrarily dependent standard normal noise coordinates is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem maximum_coordinate_plugin_risk
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (θ : ι → ℝ) (Z : ι → Ω → ℝ)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 2) :
    let L := fun ω => ((⨆ i, θ i + Z i ω) - (⨆ i, θ i)) ^ 2
    Integrable L P ∧
      (∫ ω, L ω ∂P) ≤
        Real.log ((Fintype.card ι : ℝ) * (Real.sqrt (1 - 2 * t))⁻¹) / t := by
  classical
  intro L
  have hw (ω : Ω) : ∃ i, L ω ≤ Z i ω ^ 2 :=
    max_error_sq_le_coordinate θ (fun i => Z i ω)
  have hm : AEMeasurable (fun ω => ⨆ i, θ i + Z i ω) P :=
    AEMeasurable.iSup (fun i => aemeasurable_const.add (hZ i).aemeasurable)
  have hLm : AEStronglyMeasurable L P :=
    ((hm.sub aemeasurable_const).pow_const 2).aestronglyMeasurable
  have hZi (i : ι) : Integrable (fun ω => Z i ω ^ 2) P :=
    (hZ i).hasGaussianLaw.memLp_two.integrable_sq
  have hL : Integrable L P := by
    refine (integrable_finsetSum Finset.univ (fun i _ => hZi i)).mono_nonneg
      hLm (ae_of_all _ fun ω => sq_nonneg _) ?_
    refine ae_of_all _ fun ω => ?_
    obtain ⟨i, hi⟩ := hw ω
    exact hi.trans (Finset.single_le_sum (f := fun j => Z j ω ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  let B := fun (i : ι) (ω : Ω) => Real.exp (t * Z i ω ^ 2)
  have hB (i : ι) : Integrable (B i) P :=
    (hZ i).integrable_comp (f := fun y : ℝ => Real.exp (t * y ^ 2))
      (integrable_exp_mul_sq_stdGaussian ht')
  have eB (i : ι) : (∫ ω, B i ω ∂P) = (Real.sqrt (1 - 2 * t))⁻¹ := by
    calc
      _ = ∫ y : ℝ, Real.exp (t * y ^ 2) ∂gaussianReal 0 1 :=
        (hZ i).integral_comp (f := fun y : ℝ => Real.exp (t * y ^ 2)) (by fun_prop)
      _ = _ := mgf_sq_stdGaussian t
  have point (ω : Ω) : Real.exp (t * L ω) ≤ ∑ i, B i ω := by
    obtain ⟨i, hi⟩ := hw ω
    calc
      _ ≤ B i ω := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ht.le)
      _ ≤ _ := Finset.single_le_sum (f := fun j => B j ω)
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hsum : Integrable (fun ω => ∑ i, B i ω) P :=
    integrable_finsetSum Finset.univ (fun i _ => hB i)
  have hexp : Integrable (fun ω => Real.exp (t * L ω)) P :=
    hsum.mono_nonneg (hL.const_mul t).aemeasurable.exp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ point)
  have hJ : Real.exp (∫ ω, t * L ω ∂P) ≤ ∫ ω, Real.exp (t * L ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all P fun _ => Set.mem_univ _) (hL.const_mul t) hexp
  rw [integral_const_mul] at hJ
  have he : Real.exp (t * ∫ ω, L ω ∂P) ≤
      (Fintype.card ι : ℝ) * (Real.sqrt (1 - 2 * t))⁻¹ := by
    calc
      _ ≤ ∫ ω, Real.exp (t * L ω) ∂P := hJ
      _ ≤ ∫ ω, ∑ i, B i ω ∂P := integral_mono hexp hsum point
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun i _ => hB i)]
        simp only [eB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  refine ⟨hL, (le_div_iff₀ ht).2 ?_⟩
  simpa only [mul_comm t] using hlog

end InformationTheory
