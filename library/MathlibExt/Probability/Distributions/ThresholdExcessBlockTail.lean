/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.ExponentialMaximum
import MathlibExt.Probability.ThresholdExcess

/-! # The block tail from a conditional excess distribution -/

public section

open MeasureTheory Set
open MathlibExt.Probability.ThresholdExcess (thresholdExcessCdf)

namespace ProbabilityTheory

/-- **Block exceedance probability from the conditional excess distribution.** Suppose that $n\ge1$
independent observations have common CDF $F$. Let $M_n$ be their maximum, let
$p_u=1-F(u)>0$, and let $F_u(y)$ be the probability that an observation minus $u$ is at most
$y$, conditional on the observation being strictly greater than $u$. For every $y\ge0$,
$\Pr(M_n>u+y)=1-[1-p_u(1-F_u(y))]^n$.

Source: QRM Tutorial, *Extreme value theory*,
[§5.1.1, Definition 5.1, displayed maximum CDF](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4)
and [§5.2.1, Definition 5.13](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24).
These definitions supply the two component formulas. The block-tail identity is proved here
without a continuity assumption and for every $y\ge0$, including at or beyond a finite right
endpoint. -/
theorem measureReal_maximum_gt_eq_of_threshold_excess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} {n : ℕ+} {X : Fin (n : ℕ) → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) {u y : ℝ} (hu : 0 < 1 - cdf ν u)
    (hy : 0 ≤ y) :
    μ.real {ω | u + y < ⨆ i, X i ω} =
      1 - (1 - (1 - cdf ν u) * (1 - (cond ν (Ioi u)).real {z | z - u ≤ y})) ^ (n : ℕ) := by
  -- Independence makes `μ` a probability measure, and `ν` is the law of `X 0` under `μ`.
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hX ⟨0, n.pos⟩).isProbabilityMeasure_iff.1 inferInstance
  have hF : IsDistributionFunction (cdf ν) := ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
  have he := thresholdExcessCdf (cdf ν) hF u (sub_pos.mp hu) y
  rw [measure_cdf, ite_eq_right (not_lt.mpr hy)] at he
  have hbase : 1 - (1 - cdf ν u) * (1 - (cond ν (Ioi u)).real {z | z - u ≤ y}) =
      cdf ν (u + y) := by
    rw [measureReal_def, he]; field_simp [hu.ne']; ring
  have hmeas := AEMeasurable.iSup (fun i ↦ (hX i).aemeasurable)
  have hcompl : {ω | u + y < ⨆ i, X i ω} = {ω | (⨆ i, X i ω) ≤ u + y}ᶜ := by
    ext ω; change u + y < _ ↔ ¬ _ ≤ u + y; exact not_le.symm
  have hcut : NullMeasurableSet {ω | (⨆ i, X i ω) ≤ u + y} μ :=
    hmeas.nullMeasurableSet_preimage (measurableSet_Iic (a := u + y))
  rw [hbase, hcompl, measureReal_compl₀ hcut, hind.measureReal_iSup_le]
  have hsingle (i) : μ.real {ω | X i ω ≤ u + y} = cdf ν (u + y) :=
    ((hX i).measureReal_eq (p := fun z ↦ z ≤ u + y) measurableSet_Iic).trans (cdf_eq_real _ _).symm
  simp_rw [hsingle]; simp

end ProbabilityTheory
