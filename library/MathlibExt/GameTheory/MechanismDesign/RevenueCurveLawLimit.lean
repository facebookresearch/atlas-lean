/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPriceWeakLimit
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Value laws of revenue curves under limits of the curves

For an a.e.-measurable curve `r` under the uniform quantile law, `valueLaw r` is the
distribution of the price `r(U)/U` at a uniform quantile `U ∈ (0, 1]`. For arbitrary curves the
definition still exists: if the price map is not a.e.-measurable, `Measure.map` returns a chosen
Dirac mass for this nonzero measure, not the distribution of a measurable price. This file
relates limits of curves to weak
limits of these laws, and uses that to find a best parameter among the parameters whose laws
satisfy an anonymous-pricing revenue bound at every price above a threshold.

* `valueLawPM r`: the value law as a point of `ProbabilityMeasure ℝ`, which carries the weak
  topology.
* `tendsto_valueLawPM`: if the curves `rᵢ` are a.e.-measurable for the quantile law and converge
  to `r` at almost every quantile, their value laws converge weakly. This is almost sure
  convergence implying convergence in distribution (`tendstoInDistribution_of_ae_tendsto`).
* `continuous_valueLawPM`: if each curve `r x` is a.e.-measurable and `x ↦ r x u` is continuous for
  every `u ∈ (0, 1)`, then `x ↦ valueLawPM (r x)` is weakly continuous.
* `exists_isMaxOn_anonymousFeasible`: let bidder `i` have the value law of the curve `r x i`, with
  the curves continuous in the parameter as above, and let `K` be a compact set of parameters.
  Among the parameters of `K` whose expected receipt, ties accepting and with independent values,
  is at most `B` at every common price `p > c`, a function continuous there attains its maximum,
  provided that some parameter of `K` qualifies.

Three objects stay apart: the parameter `x`, the curves `r x i` it selects, and their laws. The
weak topology is on the laws; feasibility is the revenue bound on the laws at all prices above `c`.
The closedness of that bound is
`SingleItemPricing.isClosed_setOf_forall_integral_anonymousReceipt_le`.
Each of compactness, weak continuity of the laws, continuity of the objective and existence of a
feasible parameter is needed (see the tests).

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1): Appendix A, Fact 5, for the value law of a revenue curve, and §2.4,
Program (P0), constraint (C0), for the normalized price bound, its finite-price part being
`c = B = 1`. The paper takes a best parameter in its reductions (for example Case I.1 of the proof
of Lemma 7); the continuity and existence statements here are proved from weak convergence, not
quoted from it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

open SingleItemPricing

/-- **The value law as a probability measure.** `valueLawPM r` is `valueLaw r` as a point of
`ProbabilityMeasure ℝ`, with the weak topology. For an a.e.-measurable price map this is
the distribution of `r(U)/U` at a uniform quantile `U ∈ (0, 1]`. Without that measurability,
`Measure.map` on the nonzero quantile law returns a chosen Dirac mass by convention. -/
noncomputable def valueLawPM (r : ℝ → ℝ) : ProbabilityMeasure ℝ := ⟨valueLaw r, inferInstance⟩

@[simp] theorem coe_valueLawPM (r : ℝ → ℝ) : (valueLawPM r : Measure ℝ) = valueLaw r := rfl

/-- **Convergence of curves gives weak convergence of value laws.** Let `rᵢ` and `r` be curves
that are a.e.-measurable for the uniform quantile law on `(0, 1]`, indexed along a countably
generated filter `L`. If `rᵢ(u) → r(u)` for almost every quantile `u`, then the value laws
converge weakly: `valueLawPM rᵢ → valueLawPM r`. Convergence at almost every quantile is enough;
no regularity of the curves is needed. -/
theorem tendsto_valueLawPM {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {r : ι → ℝ → ℝ} {r' : ℝ → ℝ} (hm : ∀ i, AEMeasurable (r i) quantileLaw)
    (hm' : AEMeasurable r' quantileLaw)
    (hlim : ∀ᵐ u ∂quantileLaw, Tendsto (fun i => r i u) L (𝓝 (r' u))) :
    Tendsto (fun i => valueLawPM (r i)) L (𝓝 (valueLawPM r')) :=
  (tendstoInDistribution_of_ae_tendsto (X := fun i u => r i u / u) (Z := fun u => r' u / u)
    (fun i => (hm i).div aemeasurable_id) (hm'.div aemeasurable_id)
    (hlim.mono fun u hu => hu.div_const u)).tendsto

/-- **Weakly continuous families of value laws.** Let `X` be a first-countable space of
parameters and `r x` a curve for each `x`, a.e.-measurable for the uniform quantile law. If
`x ↦ r x u` is continuous for every quantile `u ∈ (0, 1)`, then `x ↦ valueLawPM (r x)` is
continuous for the weak topology. -/
theorem continuous_valueLawPM {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {r : X → ℝ → ℝ} (hm : ∀ x, AEMeasurable (r x) quantileLaw)
    (hc : ∀ u ∈ Ioo (0 : ℝ) 1, Continuous fun x => r x u) :
    Continuous fun x => valueLawPM (r x) := by
  have hae : ∀ᵐ u ∂quantileLaw, u ∈ Ioo (0 : ℝ) 1 := by
    rw [quantileLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  rw [continuous_iff_continuousAt]
  exact fun x => tendsto_valueLawPM hm (hm x) (hae.mono fun u hu => (hc u hu).continuousAt)

/-- **A best feasible parameter exists.** Let `X` be a first-countable space of parameters and,
for each parameter `x` and each of finitely many bidders `i`, let `r x i` be a curve,
a.e.-measurable for the uniform quantile law, with `x ↦ r x i u` continuous for every
`u ∈ (0, 1)`. Bidder values are independent, bidder `i`'s value having law `valueLaw (r x i)`.
Let `K` be a compact set of parameters, and call `x` feasible when, at every common price
`p > c`, the expected receipt with ties accepting is at most `B`. If some parameter of `K` is
feasible and `f` is continuous on the feasible parameters of `K`, then `f` attains its maximum on
them.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §2.4, constraint (C0), with `c = B = 1` for its finite-price part. The
existence statement is proved here from weak continuity and compactness. -/
theorem exists_isMaxOn_anonymousFeasible {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    [FirstCountableTopology X] {r : X → ι → ℝ → ℝ}
    (hm : ∀ x i, AEMeasurable (r x i) quantileLaw)
    (hc : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, Continuous fun x => r x i u) {K : Set X} (hK : IsCompact K)
    (c B : ℝ) {f : X → ℝ}
    (hne : (K ∩ {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (r x i)) ≤ B}).Nonempty)
    (hf : ContinuousOn f (K ∩ {x | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (r x i)) ≤ B})) :
    ∃ x ∈ K ∩ {x | ∀ p > c,
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (r x i)) ≤ B},
      IsMaxOn f (K ∩ {x | ∀ p > c,
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (r x i)) ≤ B}) x :=
  (hK.inter_right (isClosed_setOf_forall_integral_anonymousReceipt_le
    (ν := fun x i => valueLawPM (r x i))
    (fun i => continuous_valueLawPM (fun x => hm x i) (hc i)) c B)).exists_isMaxOn hne hf

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
