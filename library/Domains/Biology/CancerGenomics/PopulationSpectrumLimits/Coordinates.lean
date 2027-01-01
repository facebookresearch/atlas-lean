/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-!
# Independent copies below a branching individual

An entire sequence of fresh trees can be sampled independently of the root triple.
Only after this splitting do we select as many trees as the offspring count specifies.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

/-- The noise indexed relative to a potential ancestor, including its own triple. -/
@[expose] public def below (v : Individual) (ω : Noise) : Noise := fun w ↦ ω (w ++ v)

/-- The law of the sequence of potential child subtrees for offspring law `u`. -/
@[expose] public def forestLaw (u : PMF ℕ) : Measure (ℕ → Noise) :=
  Measure.infinitePi fun _ ↦ noiseLaw u

/-- For any offspring law `u`, the countable product of copies of `noiseLaw u` has mass one. -/
public instance instProbabilityForest (u : PMF ℕ) : IsProbabilityMeasure (forestLaw u) := by
  unfold forestLaw
  infer_instance

/-- The product of uniforms used to generate the mutation gaps of one individual. -/
@[expose] public def gapLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)

/-- The countable product of uniform measures on the unit interval has total mass one. -/
public instance instProbabilityGaps : IsProbabilityMeasure gapLaw := by
  unfold gapLaw
  infer_instance

/-- Reindexing by any given suffix preserves the full tree law, by
`Measure.map_infinitePi_infinitePi_of_inj`. -/
public theorem below_preserves (u : PMF ℕ) (v : Individual) :
    MeasurePreserving (below v) (noiseLaw u) (noiseLaw u) :=
  ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Individual ↦ individualLaw u)
      (f := fun w : Individual ↦ w ++ v) fun _ _ h ↦ List.append_cancel_right h⟩

private theorem forest_preserves (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ fun i ↦ below [i] ω) (noiseLaw u) (forestLaw u) := by
  let index (p : ℕ × Individual) := p.2 ++ [p.1]
  have hinj : Function.Injective index := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    simpa [index] using congrArg List.reverse h
  have h : MeasurePreserving (fun ω : Noise ↦ fun p ↦ ω (index p)) (noiseLaw u)
      (Measure.infinitePi fun _ : ℕ × Individual ↦ individualLaw u) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Individual ↦ individualLaw u) hinj⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry ℕ Individual IndividualNoise)
      (Measure.infinitePi fun _ : ℕ × Individual ↦ individualLaw u) (forestLaw u) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry (fun _ _ ↦ individualLaw u)⟩
  exact hc.comp h

/-- The root triple and all child subtrees have product law, including potential
children whose indices are at least the offspring count. -/
public theorem root_forest (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ (ω [], fun i ↦ below [i] ω)) (noiseLaw u)
      ((individualLaw u).prod (forestLaw u)) := by
  have hi : iIndepFun (fun v : Individual ↦ fun ω : Noise ↦ ω v) (noiseLaw u) :=
    iIndepFun_infinitePi (P := fun _ : Individual ↦ individualLaw u)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  let S : Set Individual := {[]}
  have hm : Measurable (fun w : (↑(Sᶜ) → IndividualNoise) ↦
      fun (i : ℕ) (v : Individual) ↦ w ⟨v ++ [i], by simp [S]⟩) := by fun_prop
  have hi' : IndepFun (fun ω : Noise ↦ ω []) (fun ω ↦ fun i ↦ below [i] ω) (noiseLaw u) :=
    (hi.indepFun_set S Sᶜ disjoint_compl_right measurable_pi_apply).comp
      (measurable_pi_apply (⟨[], rfl⟩ : S)) hm
  have h₀ := measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) []
  have h₁ := forest_preserves u
  refine ⟨h₀.measurable.prodMk h₁.measurable, ?_⟩
  rw [hi'.map_prod_eq_prod_map_map h₀.measurable.aemeasurable h₁.measurable.aemeasurable,
    h₁.map_eq]
  exact congrArg (fun μ ↦ μ.prod (forestLaw u)) h₀.map_eq

/-- At positive lifetime rate `a`, the root mutation uniforms, the pair of root
lifetime and offspring count, and the entire forest have the displayed product law.
The lifetime transform uses `BirthDeathTumourTree.hasLaw_negLog`. -/
public theorem clocks_forest {a : ℝ} (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ ((ω []).2.2,
      (lifetime a ω [], offspring ω []), fun i ↦ below [i] ω)) (noiseLaw u)
      (gapLaw.prod (((expMeasure a).prod u.toMeasure).prod (forestLaw u))) := by
  let := isProbabilityMeasure_expMeasure ha
  have h := (BirthDeathTumourTree.hasLaw_negLog ha).measurePreserving
    (BirthDeathTumourTree.measurable_negLog a)
  have hp := h.prod (MeasurePreserving.id (u.toMeasure.prod gapLaw))
  have hr := (MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (expMeasure a) u.toMeasure gapLaw)).comp hp
  exact (measurePreserving_prodAssoc gapLaw ((expMeasure a).prod u.toMeasure)
    (forestLaw u)).comp (((Measure.measurePreserving_swap.comp hr).prod
      (MeasurePreserving.id (forestLaw u))).comp (root_forest u))

/-- At positive lifetime rate, the joint law of the root lifetime, root
offspring count, and sequence of potential child trees is the product of the
exponential law, the offspring law, and the forest law. -/
public theorem split_preserves {a : ℝ} (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ ((lifetime a ω [], offspring ω []),
      fun i ↦ below [i] ω)) (noiseLaw u)
      (((expMeasure a).prod u.toMeasure).prod (forestLaw u)) := by
  let := isProbabilityMeasure_expMeasure ha
  exact measurePreserving_snd.comp (clocks_forest ha u)

/-- The lifetime at any address is nonnegative when the lifetime rate is positive,
including at the exceptional zero coordinate. -/
public theorem lifetime_nonneg {a : ℝ} (ha : 0 < a) (ω : Noise) (v : Individual) :
    0 ≤ lifetime a ω v :=
  div_nonneg (neg_nonneg.mpr (log_nonpos (ω v).1.property.1 (ω v).1.property.2)) ha.le

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
