/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IdiosyncraticSignalProcess

/-!
# Tests for idiosyncratic signal processes

In the setting of an idiosyncratic signal process, the conditional profile distributions and the
conditional Fubini extensions are probability measures, and the process of the agents' own
signals has negligible influence almost everywhere. Over any atomless probability space of agents,
one state, one signal, one profile, the product extension and a constant derived signal form an
idiosyncratic signal process.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
read in the published version hosted by the author, Section 2 and Section 3.2 (Definition 4 and
Remark 1).
-/

namespace DomainsTest.Economics.IdiosyncraticSignalProcess

open MeasureTheory ProbabilityTheory Domains.Economics.IdiosyncraticSignalProcess

variable {I : Type*} [MeasurableSpace I] {S : Type*} [MeasurableSpace S] [Fintype S]
  [DiscreteMeasurableSpace S] {T₀ : Type*} [Fintype T₀] {T : Type*} [MeasurableSpace T]

/-- In the setting, every conditional profile distribution is a probability measure. -/
example {lam : Measure I} {sig : T → I → T₀} {P : Measure (S × T)} {mW : MeasurableSpace (I × T)}
    {Q : S → Measure[mW] (I × T)} (h : IsSignalSetting lam sig P mW Q) (s : S) :
    IsProbabilityMeasure (stateProfileLaw P s) := by
  have := h.isProbabilityMeasure_P
  exact isProbabilityMeasure_stateProfileLaw (h.state_pos s)

/-- In the setting, every conditional Fubini extension is a probability measure. -/
example {lam : Measure I} {sig : T → I → T₀} {P : Measure (S × T)} {mW : MeasurableSpace (I × T)}
    {Q : S → Measure[mW] (I × T)} (h : IsSignalSetting lam sig P mW Q) (s : S) :
    IsProbabilityMeasure (Q s) := by
  have := h.isProbabilityMeasure_lam
  have := h.isProbabilityMeasure_P
  have := isProbabilityMeasure_stateProfileLaw (h.state_pos s)
  exact (h.isFubiniExtension s).isProbabilityMeasure

/-- The process of the agents' own signals satisfies the negligible-influence condition for
almost every agent. -/
example [MeasurableSingletonClass I] {lam : Measure I} [IsProbabilityMeasure lam]
    (hlam : IsAtomless lam) (sig : T → I → T₀) :
    ∀ᵐ i ∂lam, ∃ A : Set I, MeasurableSet A ∧ lam A = 1 ∧
      ∀ j ∈ A, ∀ t t' : T, (∀ k, k ≠ i → sig t k = sig t' k) → sig t j = sig t' j :=
  Filter.Eventually.of_forall (negligibleInfluence_signal hlam sig)

/-- Over any atomless probability space of agents, with one state, one signal and one profile,
the product of the agent space with the conditional profile distribution is a Fubini extension,
and a constant derived signal is an idiosyncratic signal process. -/
example [MeasurableSingletonClass I] {lam : Measure I} [IsProbabilityMeasure lam]
    (hlam : IsAtomless lam) :
    IsIdiosyncraticSignalProcess lam (fun (_ : Unit) (_ : I) => ()) (Measure.dirac ((), ()))
      inferInstance (fun s => lam.prod (stateProfileLaw (Measure.dirac ((), ())) s))
      (fun (_ : I × Unit) => ()) := by
  have hpos : ∀ s : Unit, Measure.dirac ((), ()) (Prod.fst ⁻¹' {s}) ≠ 0 := by
    intro s
    rw [show (Prod.fst ⁻¹' {s} : Set (Unit × Unit)) = Set.univ by ext; simp, measure_univ]
    exact one_ne_zero
  have hprob : ∀ s : Unit, IsProbabilityMeasure (stateProfileLaw (Measure.dirac ((), ())) s) :=
    fun s => isProbabilityMeasure_stateProfileLaw (hpos s)
  refine ⟨⟨inferInstance, hlam, fun _ _ _ => rfl, fun _ _ _ => ⟨(), by funext; rfl⟩,
    fun i => ⟨⊤, ?_⟩, inferInstance, hpos, fun s => ?_⟩, measurable_const,
    Filter.Eventually.of_forall fun _ => ⟨Set.univ, MeasurableSet.univ, measure_univ,
      fun _ _ _ _ _ => rfl⟩, fun s => ?_⟩
  · have hall : ∀ (m : MeasurableSpace Unit) (u : Set Unit), MeasurableSet[m] u := fun m u =>
      Subsingleton.set_cases (p := fun u => MeasurableSet[m] u) (@MeasurableSet.empty _ m)
        (@MeasurableSet.univ _ m) u
    exact MeasurableSpace.ext fun u => iff_of_true (hall _ u) (hall _ u)
  · have := hprob s
    exact isFubiniExtension_prod lam _
  · have := hprob s
    exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      indepFun_const_left () _

end DomainsTest.Economics.IdiosyncraticSignalProcess
