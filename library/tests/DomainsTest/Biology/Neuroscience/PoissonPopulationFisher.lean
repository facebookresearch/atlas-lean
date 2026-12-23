/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PoissonPopulationFisher
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Basic

/-!
# Tests for the Fisher information of an independent Poisson population

One neuron with the exponential tuning curve `f(s) = exp(s₀)` on the whole line `ℝ¹`, exposure
`T = 1`, and the Poisson count law as the model's response law. Along the unit vector the Fisher
information of the scalar stimulus `x` is `f'(x)² / f(x) = exp(x)`; the operator formula also
applies at every stimulus.
-/

namespace DomainsTest.Biology.Neuroscience.PoissonPopulationFisher

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ParametricNeuralTuningWanted
open Domains.Biology.Neuroscience.PoissonPopulationFisher

/-- The exponential tuning curve of the one neuron. -/
private noncomputable def f (s : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : ℝ := Real.exp (s 0)

/-- The independent Poisson count law with means `f(s)`. -/
private noncomputable def P (s : EuclideanSpace ℝ (Fin 1)) : Measure (Fin 1 → ℕ) :=
  Measure.pi fun i => poissonMeasure (1 * f s i).toNNReal

private instance (s : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (P s) := by
  unfold P
  infer_instance

private theorem hasLaw_eval (s : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    HasLaw (fun ω : Fin 1 → ℕ => ω i) (poissonMeasure (1 * f s i).toNNReal) (P s) :=
  (measurePreserving_eval (fun i => poissonMeasure (1 * f s i).toNNReal) i).hasLaw

private theorem indep (s : EuclideanSpace ℝ (Fin 1)) :
    iIndepFun (fun i (ω : Fin 1 → ℕ) => ω i) (P s) :=
  iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

/-- The Poisson count law, as a count response law of the tuning model. -/
private noncomputable def response :
    CountResponseLaw (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 1 fun s => f s.val where
  law s := P s.val
  probability s := inferInstance
  integrable s i :=
    ((measurePreserving_eval (fun i => poissonMeasure (1 * f s.val i).toNNReal) i).integrable_comp
      (measurable_of_countable fun k : ℕ => (k : ℝ)).aestronglyMeasurable).2
      (integrable_natCast_poissonMeasure _)
  mean s i := by
    rw [show (fun r : Fin 1 → ℕ => (r i : ℝ)) = (fun k : ℕ => (k : ℝ)) ∘ fun r => r i from rfl,
      (hasLaw_eval s.val i).integral_comp (measurable_of_countable _).aestronglyMeasurable,
      integral_natCast_poissonMeasure, Real.coe_toNNReal _ (by simp [f, (Real.exp_pos _).le])]

/-- The one-neuron exponential tuning model on `ℝ¹`. -/
private noncomputable def model : EuclideanPopulationTuningModel 1 1 Set.univ 1 f where
  dimension_pos := le_rfl
  population_pos := le_rfl
  domain_open := isOpen_univ
  exposure_pos := one_pos
  regularity _ := (Real.contDiff_exp.comp (EuclideanSpace.proj (0 : Fin 1)).contDiff).contDiffOn
  positive _ _ _ := Real.exp_pos _
  response := Sum.inl response

/-- Along the unit vector, the scalar Fisher information at `x` is `exp(x)`. -/
example (x : ℝ) :
    MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
      (fun y (k : Fin 1 → ℕ) => (P (y • EuclideanSpace.single 0 1)).real {ω | ∀ i, ω i = k i})
      x = Real.exp x := by
  have hf := independent_poisson_population_fisher_information model P (fun _ i ω => ω i)
    (fun s _ i => hasLaw_eval s i) (fun s _ => indep s)
  refine (hf.1 (EuclideanSpace.single 0 1) x (Set.mem_univ _)).trans ?_
  have h : (fun y : ℝ => f (y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = Real.exp := by
    funext y
    simp [f]
  simp only [Fin.sum_univ_one, one_mul, h, Real.deriv_exp]
  have hx : f (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = Real.exp x := congrFun h x
  rw [hx, sq, mul_div_assoc, div_self (Real.exp_pos x).ne', mul_one]

/-- The operator formula holds at every stimulus. -/
example (s : EuclideanSpace ℝ (Fin 1)) :
    MathlibExt.Probability.Statistics.VectorInference.fisherInformation Measure.count
      (fun t (k : Fin 1 → ℕ) => (P t).real {ω | ∀ i, ω i = k i}) s =
      (1 : ℝ) • ∑ i, (f s i)⁻¹ • InnerProductSpace.rankOne ℝ (gradient (fun t => f t i) s)
        (gradient (fun t => f t i) s) :=
  (independent_poisson_population_fisher_information model P (fun _ i ω => ω i)
    (fun s _ i => hasLaw_eval s i) (fun s _ => indep s)).2 s (Set.mem_univ s)

end DomainsTest.Biology.Neuroscience.PoissonPopulationFisher
