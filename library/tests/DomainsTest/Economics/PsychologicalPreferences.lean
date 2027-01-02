/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PsychologicalPreferences
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Tests of psychological preferences

Exercise the Blackwell order with both pointwise and constant splits. In a binary guessing
problem every fixed action has a policy-independent value, whereas observing the state allows
the agent to guess it correctly.
-/

open MeasureTheory Set TopologicalSpace Domains.Economics.PsychologicalPreferences

namespace PsychologicalPreferencesTest

variable {Θ : Type*} [MeasurableSpace Θ]

private noncomputable def noInformation (μ : ProbabilityMeasure Θ) : informationPolicies μ := by
  refine ⟨diracProba μ, fun s hs => ?_⟩
  exact lintegral_dirac' μ ((Measure.measurable_coe hs).comp measurable_subtype_coe)

variable [TopologicalSpace Θ] [BorelSpace Θ] [CompactSpace Θ] [MetrizableSpace Θ]
  {μ : ProbabilityMeasure Θ}

-- Split each posterior into the point mass at itself, even for a nonatomic policy.
private theorem moreInformative_self (p : informationPolicies μ) : MoreInformative p p := by
  have : BorelSpace (ProbabilityMeasure Θ) := borelSpace_belief Θ
  refine ⟨fun t => noInformation t.val, ?_, fun S hS => ?_⟩
  · exact (Measure.measurable_dirac.comp measurable_subtype_coe).subtype_mk
  · have hs : MeasurableSet p.val.toMeasure.support := Measure.isClosed_support.measurableSet
    change p.val.toMeasure S =
      ∫⁻ t : p.val.toMeasure.support, Measure.dirac t.val S ∂(p.val.toMeasure.comap Subtype.val)
    rw [lintegral_subtype_comap hs (fun ν => Measure.dirac ν S),
      Measure.restrict_eq_self_of_ae_mem (μ := p.val.toMeasure) (s := p.val.toMeasure.support)
        Measure.support_mem_ae]
    simp only [Measure.dirac_apply' _ hS, lintegral_indicator hS, Pi.one_apply, lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]

-- The sole posterior under no disclosure can be split according to any admissible policy.
private theorem moreInformative_noInformation (p : informationPolicies μ) :
    MoreInformative p (noInformation μ) := by
  have : BorelSpace (ProbabilityMeasure Θ) := borelSpace_belief Θ
  let q := (noInformation μ).val.toMeasure
  have hs : q.support ⊆ {μ} := Measure.support_subset_of_isClosed isClosed_singleton (by
    change ∀ᵐ t ∂Measure.dirac μ, t ∈ ({μ} : Set (ProbabilityMeasure Θ))
    simp)
  have hp (t : q.support) : p.val ∈ informationPolicies t.val := by
    rw [show t.val = μ from hs t.property]
    exact p.property
  refine ⟨fun t => ⟨p.val, hp t⟩, measurable_const, fun S _ => ?_⟩
  change p.val.toMeasure S = ∫⁻ _ : q.support, p.val.toMeasure S ∂(q.comap Subtype.val)
  rw [lintegral_subtype_comap Measure.isClosed_support.measurableSet (fun _ => p.val.toMeasure S),
    Measure.restrict_eq_self_of_ae_mem (μ := q) (s := q.support) Measure.support_mem_ae,
    lintegral_const]
  simp [q]

-- Every feasible deviation is more informative, so behavioral aversion suffices for optimality.
private theorem noInformation_optimal [Nonempty Θ] {A : Type*} [TopologicalSpace A]
    [MetrizableSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    (g : Agent Θ A) (hg : g.BehaviorallyInformationAverse) : g.IsOptimal (noInformation g.prior) :=
  fun p => hg p _ (moreInformative_noInformation p)

-- In particular a negative payoff must not be truncated to zero.
omit [TopologicalSpace Θ] [BorelSpace Θ] [CompactSpace Θ] [MetrizableSpace Θ] in
private theorem policyValue_negative (p : informationPolicies μ) :
    policyValue p (fun _ => -1) = -1 := by
  rw [policyValue_of_integrable p (integrable_const _)]
  simp

private noncomputable def guess (π : ProbabilityMeasure Bool) (hπ : π.toMeasure.support = univ) :
    Agent Bool Bool where
  prior := π
  fullSupport := hπ
  utility x := ({x.1} : Set Bool).indicator 1 x.2.1
  measurable_utility := by
    have h : Measurable (fun p : Bool × Bool => ({p.1} : Set Bool).indicator (1 : Bool → ℝ) p.2) :=
      measurable_of_countable _
    exact h.comp (measurable_fst.prodMk measurable_snd.fst)
  integrable_utility a ν := (integrable_const (1 : ℝ)).indicator (measurableSet_singleton a)
  regularity := by
    left
    apply continuous_prod_of_discrete_left.mpr
    intro a
    let f : C(Bool, ℝ) := ⟨({a} : Set Bool).indicator 1, continuous_of_discreteTopology⟩
    exact ProbabilityMeasure.continuous_integral_continuousMap f

variable (π : ProbabilityMeasure Bool) (hπ : π.toMeasure.support = univ)

private theorem guess_neutral : (guess π hπ).PsychologicallyInformationNeutral := by
  intro a p q _
  have h (r : informationPolicies π) :
      policyValue r (reducedUtility (guess π hπ).utility a) = (π.toMeasure {a} : EReal) := by
    have he (ν : ProbabilityMeasure Bool) :
        reducedUtility (guess π hπ).utility a ν = ν.toMeasure.real {a} :=
      integral_indicator_one (measurableSet_singleton a)
    simp only [policyValue, he, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr measureReal_nonneg),
      lintegral_zero, EReal.coe_ennreal_zero, sub_zero, ofReal_measureReal (measure_ne_top _ _)]
    exact congrArg (fun x : ENNReal => (x : EReal)) (r.property {a} (measurableSet_singleton a))
  exact (h p).trans (h q).symm

private theorem guess_after_disclosure (θ : Bool) :
    (guess π hπ).indirectUtility (diracProba θ) = 1 := by
  have hm := (guess π hπ).isGreatest_indirectUtility (diracProba θ)
  have he (a : Bool) : reducedUtility (guess π hπ).utility a (diracProba θ) =
      if θ = a then 1 else 0 := by
    simp [reducedUtility, guess, diracProba, indicator]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := hm.1
    simp only [← ha, he]
    split <;> simp
  · simpa [he] using hm.2 (mem_range_self θ)

end PsychologicalPreferencesTest
