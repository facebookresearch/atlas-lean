/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.MarkovChainFunctionCK

/-! # Harmonic and superharmonic functions along a Markov chain -/

public section

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open MathlibExt.Probability.MarkovChainFunctionCK.IsMarkovChain (condExp_one_step_eq_integral)

namespace MathlibExt.Probability.MarkovChainChapmanKolmogorov.IsMarkovChain

/-- **Harmonic and superharmonic tests for a Markov chain.** Let $(X_n)$ be a Markov chain
with transition kernel $K$ relative to a filtration $(\mathcal F_n)$ on a probability space.
For a bounded measurable real function $f$ on the state space, put
$Kf(x)=\int f(y)\,K(x,dy)$. If $Kf=f$ at every state, then $(f(X_n))$ is a martingale;
if $Kf\le f$ at every state, then $(f(X_n))$ is a supermartingale. Both conclusions use
$(\mathcal F_n)$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Theorem 5.2.3, p. 275](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=283)
(the Markov property), and
[Exercise 5.3.7, p. 287](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=295),
which identifies superharmonic functions on a countable state space with supermartingales
$f(X_n)$; the source does not state the harmonic case or the general state space. -/
theorem harmonic_and_superharmonic_tests {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m}
    {X : ℕ → Ω → S} {K : Kernel S S} [IsMarkovKernel K] (hX : IsMarkovChain X ℱ K μ)
    {f : S → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ((∀ x, (∫ y, f y ∂K x) = f x) → Martingale (fun n ↦ f ∘ X n) ℱ μ) ∧
    ((∀ x, (∫ y, f y ∂K x) ≤ f x) → Supermartingale (fun n ↦ f ∘ X n) ℱ μ) := by
  have had : StronglyAdapted ℱ (fun n ↦ f ∘ X n) :=
    fun n ↦ (hf.comp (hX.adapted n)).stronglyMeasurable
  have hi (n : ℕ) : Integrable (f ∘ X n) μ := by
    obtain ⟨C, hC⟩ := hb
    exact Integrable.of_bound (hf.comp hX.adapted.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ hC (X n ω))
  have hstep := fun n ↦ condExp_one_step_eq_integral hX n hf.stronglyMeasurable hb
  constructor
  · intro h
    exact martingale_nat had hi fun n ↦ ((hstep n).trans <|
      Eventually.of_forall fun ω ↦ h (X n ω)).symm
  · intro h
    refine supermartingale_nat had hi fun n ↦ ?_
    exact (hstep n).le.trans (Eventually.of_forall fun ω ↦ h (X n ω))

end MathlibExt.Probability.MarkovChainChapmanKolmogorov.IsMarkovChain
