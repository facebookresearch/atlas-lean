/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Disclosure to an agent with psychological preferences

A posterior enters the payoff twice: it determines how to average over states and it can
itself affect the payoff in each state. A psychological comparison keeps the action fixed;
a behavioral comparison lets the agent optimize separately at each posterior.

We use the weak topology on `ProbabilityMeasure` throughout. `borelSpace_belief` identifies
its Borel sets with the measurable sets used by Mathlib for laws of posteriors. There is no
full-support requirement on the mean of a conditional policy in `MoreInformative`.

## References

* [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*, American Economic
  Journal: Microeconomics 10(4) (2018), 67–93 (Section I: the environment, footnote 5 on
  spaces, reduced preferences and the indirect utility, Definition 1 and footnote 9 on the
  Blackwell order; Section II: Definition 2; Section III: optimal
  policies)][lipnowski2018disclosure] (not read; unverified).
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Domains.Economics.PsychologicalPreferences

open MeasurableSpace in
/-- On a compact metrizable Borel state space, the evaluation σ-algebra of beliefs is the
Borel σ-algebra of weak convergence. Derived here to identify the measurable spaces used for
posterior laws and for the utility function. -/
theorem borelSpace_belief (Θ : Type*) [TopologicalSpace Θ] [MetrizableSpace Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] : BorelSpace (ProbabilityMeasure Θ) := by
  -- Evaluation on open sets is lower semicontinuous by the portmanteau theorem.
  have h : @Measurable (ProbabilityMeasure Θ) (Measure Θ) (borel _) _
      ProbabilityMeasure.toMeasure := by
    let : MeasurableSpace (ProbabilityMeasure Θ) := borel _
    have : BorelSpace (ProbabilityMeasure Θ) := ⟨rfl⟩
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq
      isPiSystem_isOpen fun s hs => ?_
    exact (lowerSemicontinuous_iff_le_liminf.mpr (fun μ =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto Filter.tendsto_id hs)).measurable
  have hle : (inferInstance : MeasurableSpace (ProbabilityMeasure Θ)) ≤ borel _ :=
    measurable_iff_comap_le.mp h
  -- Conversely, evaluation on a countable generating algebra embeds the Borel belief space.
  let C := generateSetAlgebra (countableGeneratingSet Θ)
  have : Countable C := (countable_generateSetAlgebra countable_countableGeneratingSet).to_subtype
  have hgen : ‹MeasurableSpace Θ› = MeasurableSpace.generateFrom C := by
    simp only [C, generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hC : IsPiSystem C := fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  let e : ProbabilityMeasure Θ → C → ℝ≥0∞ := fun ν s => ν.toMeasure s.val
  have inj : Function.Injective e := by
    intro μ ν heq
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_generate_finite C hgen hC (fun s hs => congrFun heq ⟨s, hs⟩) (by simp)
  have he : Measurable e := by
    apply Measurable.of_eval
    intro s
    have hs : MeasurableSet s.val := by rw [hgen]; exact measurableSet_generateFrom s.property
    exact (Measure.measurable_coe hs).comp measurable_subtype_coe
  refine ⟨hle.antisymm (le_trans ?_ (measurable_iff_comap_le.mp he))⟩
  have hm := he.mono hle le_rfl
  let : MeasurableSpace (ProbabilityMeasure Θ) := borel _
  have : BorelSpace (ProbabilityMeasure Θ) := ⟨rfl⟩
  let : MetricSpace (ProbabilityMeasure Θ) := metrizableSpaceMetric _
  exact (hm.measurableEmbedding inj).comap_eq.symm.le

variable {Θ A : Type*} [MeasurableSpace Θ]

/-- **Information policies.** A law of posteriors has mean `μ` if, for every measurable state
set, its expected posterior probability equals the prior probability of that set.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section I, Definition 1)][lipnowski2018disclosure] (not read; unverified). -/
def informationPolicies (μ : ProbabilityMeasure Θ) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {p | ∀ s, MeasurableSet s → ∫⁻ ν, ν.toMeasure s ∂p.toMeasure = μ.toMeasure s}

/-- **Reduced utility.** Average the payoff at action `a` and posterior `ν` over the state
using `ν` itself. The real integral is zero for a nonintegrable payoff; `Agent` requires the
expectation to be finite at every action and posterior.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section I, reduced preferences)][lipnowski2018disclosure] (not read; unverified). -/
def reducedUtility (u : A × Θ × ProbabilityMeasure Θ → ℝ) (a : A) (ν : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, u (a, θ, ν) ∂ν.toMeasure

/-- **Expected value of a policy.** Integrate a real payoff on posteriors as its positive
part minus its negative part in the extended reals. For upper semicontinuous payoffs on the
compact belief space the positive part is bounded, but the expectation can be minus infinity.
For arbitrary payoffs the convention for infinity minus infinity is minus infinity.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2; Section III, optimal policies)][lipnowski2018disclosure]
(not read; unverified). -/
def policyValue {μ : ProbabilityMeasure Θ} (p : informationPolicies μ)
    (f : ProbabilityMeasure Θ → ℝ) : EReal :=
  ((∫⁻ ν, ENNReal.ofReal (f ν) ∂p.val.toMeasure) : EReal) -
    ((∫⁻ ν, ENNReal.ofReal (-f ν) ∂p.val.toMeasure) : EReal)

/-- For an integrable payoff on posteriors, the policy value agrees with its real integral.
Derived here. -/
theorem policyValue_of_integrable {μ : ProbabilityMeasure Θ} (p : informationPolicies μ)
    {f : ProbabilityMeasure Θ → ℝ} (hf : Integrable f p.val.toMeasure) :
    policyValue p f = (∫ ν, f ν ∂p.val.toMeasure : ℝ) := by
  have hneg : Integrable (fun ν => -f ν) p.val.toMeasure := hf.neg
  rw [policyValue, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hneg.lintegral_lt_top.ne]

variable [TopologicalSpace Θ] [BorelSpace Θ]

/-- **Blackwell order.** Policy `p` is more informative than `q` if each belief `t` in the
support of `q` can be split according to a law with mean `t`, measurably in `t`, so that the
resulting mixture agrees with `p` on every measurable set of beliefs. The measure on the
support is the pullback of `q` along the inclusion.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section I, Definition 1 and footnote 9)][lipnowski2018disclosure] (not read; unverified). -/
def MoreInformative {μ : ProbabilityMeasure Θ} (p q : informationPolicies μ) : Prop :=
  ∃ r : (t : q.val.toMeasure.support) → informationPolicies t.val,
    Measurable (fun t => (r t).val) ∧ ∀ S, MeasurableSet S →
      p.val.toMeasure S = ∫⁻ t, (r t).val.toMeasure S ∂(q.val.toMeasure.comap Subtype.val)

/-- **An agent with psychological preferences.** States and actions lie in nonempty compact
metrizable spaces with their Borel sets. The prior has full support. The measurable payoff
depends on action, state and posterior. Its expectation over the state under that posterior
is real-valued (hence integrable) and jointly continuous in action and posterior, or jointly
upper semicontinuous with finitely many states.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section I, the environment, footnote 5 on spaces and reduced preferences)][lipnowski2018disclosure]
(not read; unverified). -/
structure Agent (Θ A : Type*) [TopologicalSpace Θ] [CompactSpace Θ] [MetrizableSpace Θ]
    [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] where
  /-- The prior belief. -/
  prior : ProbabilityMeasure Θ
  /-- Every state belongs to the support of the prior. -/
  fullSupport : prior.toMeasure.support = univ
  /-- Payoff as a function of action, state and posterior. -/
  utility : A × Θ × ProbabilityMeasure Θ → ℝ
  /-- Joint measurability of the payoff. -/
  measurable_utility : Measurable utility
  /-- The state average defining reduced utility exists as a finite real number. -/
  integrable_utility : ∀ a ν, Integrable (fun θ => utility (a, θ, ν)) ν.toMeasure
  /-- Regularity of the state average, not of the primitive payoff. -/
  regularity : Continuous (Function.uncurry (reducedUtility utility)) ∨
    UpperSemicontinuous (Function.uncurry (reducedUtility utility)) ∧ Finite Θ

namespace Agent

variable [CompactSpace Θ] [MetrizableSpace Θ] [Nonempty Θ] [TopologicalSpace A] [CompactSpace A]
  [MetrizableSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] (g : Agent Θ A)

/-- **Indirect utility.** At each posterior take the maximum, over all actions, of the
agent's expected payoff under that posterior.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section I, indirect utility)][lipnowski2018disclosure] (not read; unverified). -/
def indirectUtility (ν : ProbabilityMeasure Θ) : ℝ :=
  ⨆ a, reducedUtility g.utility a ν

/-- The indirect utility is attained and bounds the reduced utility of every action.
Derived here from upper semicontinuity and compactness of the nonempty action space. -/
theorem isGreatest_indirectUtility (ν : ProbabilityMeasure Θ) :
    IsGreatest (range fun a => reducedUtility g.utility a ν) (g.indirectUtility ν) := by
  have hu := g.regularity.elim Continuous.upperSemicontinuous And.left
  have h : UpperSemicontinuous (fun a => reducedUtility g.utility a ν) :=
    hu.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, -, ha⟩ := (h.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  have hmax : IsGreatest (range fun b => reducedUtility g.utility b ν)
      (reducedUtility g.utility a ν) := by
    refine ⟨mem_range_self a, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact ha (mem_univ b)
  rw [indirectUtility, iSup, hmax.csSup_eq]
  exact hmax

/-- The agent's indirect utility is upper semicontinuous on beliefs. Derived here by projecting
closed upper level sets along the compact action space. -/
theorem upperSemicontinuous_indirectUtility : UpperSemicontinuous g.indirectUtility := by
  have hu := g.regularity.elim Continuous.upperSemicontinuous And.left
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun b => ?_
  have heq : g.indirectUtility ⁻¹' Ici b =
      Prod.snd '' (Function.uncurry (reducedUtility g.utility) ⁻¹' Ici b) := by
    ext ν
    obtain ⟨⟨a, ha⟩, hmax⟩ := g.isGreatest_indirectUtility ν
    constructor
    · intro hb
      exact ⟨(a, ν), (show b ≤ g.indirectUtility ν from hb).trans ha.ge, rfl⟩
    · rintro ⟨⟨c, ν⟩, hc, rfl⟩
      exact (show b ≤ reducedUtility g.utility c ν from hc).trans (hmax (mem_range_self c))
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (upperSemicontinuous_iff_isClosed_preimage.mp hu b)

/-- **Psychologically information-loving.** For every fixed action a more informative policy
weakly raises expected reduced utility, comparing policies with the agent's prior.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def PsychologicallyInformationLoving : Prop :=
  ∀ (a : A) (p q : informationPolicies g.prior), MoreInformative p q →
    policyValue p (reducedUtility g.utility a) ≥ policyValue q (reducedUtility g.utility a)

/-- **Psychologically information-averse.** For every fixed action a more informative policy
weakly lowers expected reduced utility, comparing policies with the agent's prior.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def PsychologicallyInformationAverse : Prop :=
  ∀ (a : A) (p q : informationPolicies g.prior), MoreInformative p q →
    policyValue p (reducedUtility g.utility a) ≤ policyValue q (reducedUtility g.utility a)

/-- **Psychologically information-neutral.** For every fixed action a more informative policy
preserves expected reduced utility, comparing policies with the agent's prior.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def PsychologicallyInformationNeutral : Prop :=
  ∀ (a : A) (p q : informationPolicies g.prior), MoreInformative p q →
    policyValue p (reducedUtility g.utility a) = policyValue q (reducedUtility g.utility a)

/-- **Behaviorally information-loving.** Among policies with the agent's prior, greater
informativeness weakly raises the expected maximum over actions of reduced utility.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def BehaviorallyInformationLoving : Prop :=
  ∀ p q : informationPolicies g.prior, MoreInformative p q →
    policyValue p g.indirectUtility ≥ policyValue q g.indirectUtility

/-- **Behaviorally information-averse.** Among policies with the agent's prior, greater
informativeness weakly lowers the expected maximum over actions of reduced utility.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def BehaviorallyInformationAverse : Prop :=
  ∀ p q : informationPolicies g.prior, MoreInformative p q →
    policyValue p g.indirectUtility ≤ policyValue q g.indirectUtility

/-- **Behaviorally information-neutral.** Among policies with the agent's prior, greater
informativeness preserves the expected maximum over actions of reduced utility.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section II, Definition 2)][lipnowski2018disclosure] (not read; unverified). -/
def BehaviorallyInformationNeutral : Prop :=
  ∀ p q : informationPolicies g.prior, MoreInformative p q →
    policyValue p g.indirectUtility = policyValue q g.indirectUtility

/-- **Optimal policy.** No other policy with this prior has greater expected indirect utility.

Source: [E. Lipnowski and L. Mathevet, *Disclosure to a psychological audience*
(Section III, optimal policies)][lipnowski2018disclosure] (not read; unverified). -/
def IsOptimal (p : informationPolicies g.prior) : Prop :=
  ∀ q : informationPolicies g.prior,
    policyValue p g.indirectUtility ≥ policyValue q g.indirectUtility

end Agent

end Domains.Economics.PsychologicalPreferences
