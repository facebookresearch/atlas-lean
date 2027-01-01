/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.TotalVariationDistance

@[expose] public section

namespace WantedExt.ComputerScience.TotalVariationIndistinguishabilityWanted

open MeasureTheory
open MathlibExt.Probability.TotalVariationDistance

/-- **Total-variation indistinguishable learning rules.** Let $X$ and $H$ be measurable spaces
of examples and hypotheses, respectively. For $n \in \mathbb{N}$ and $\rho \in \mathbb{R}$,
a rule $A$ assigning a posterior law $A(S)$ on $H$ to each sample $S \in X^n$ is
$n$-sample $\rho$-TV indistinguishable exactly when the following holds for every probability
law $D$ on $X$: for independent samples $S,S'$ with law $D^n$, the distance
$d_{\mathrm{TV}}(A(S),A(S'))$ is integrable and
$\mathbb{E}[d_{\mathrm{TV}}(A(S),A(S'))] \le \rho$. The distance compares the posterior
laws themselves, without shared randomness.

Source: A. Kalavasis, A. Karbasi, S. Moran, and G. Velegkas, “Statistical Indistinguishability
of Learning Algorithms,” ICML (2023), Definition 4. -/
def_wanted totalVariationIndistinguishability
    {X : Type*} {H : Type*} [MeasurableSpace X] [MeasurableSpace H] (n : ℕ) (ρ : ℝ) :
    { P : ((Fin n → X) → ProbabilityMeasure H) → Prop //
      ∀ A, P A ↔ ∀ D : ProbabilityMeasure X,
        let μ : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => (D : Measure X))
        let ν := μ.prod μ
        let d := fun p : (Fin n → X) × (Fin n → X) =>
          totalVariationDist (A p.1 : Measure H) (A p.2 : Measure H)
        Integrable d ν ∧ (∫ p, d p ∂ν) ≤ ρ }

end WantedExt.ComputerScience.TotalVariationIndistinguishabilityWanted
