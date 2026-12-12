/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Total correlation of a neural population response

The total correlation `WantedExt.Biology.TotalCorrelationWanted.totalCorrelation` of a joint
probability law on a finite product of response spaces: the Kullback–Leibler divergence from the
law to the product of its coordinate marginals, bundled with that formula. The declaration keeps
the full name under which it was stated as a wanted definition, so its page stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.TotalCorrelationWanted

open MeasureTheory InformationTheory
open scoped ENNReal

/-- **Total correlation (multi-information / redundancy).** Let `N ≥ 1`, let each `E i`
be a measurable response space, and let `P` be the joint probability law of a neural
population response in `∀ i : Fin N, E i`. Its total correlation is
`R(P) = klDiv P (Measure.pi (fun i => P.map (fun y => y i))) ∈ [0, ∞]`,
the Kullback–Leibler divergence from the joint law to the product of its coordinate
marginals. Natural logarithms give units of nats; infinite divergence is allowed.

Sources: H. B. Barlow, "Possible principles underlying the transformations of sensory
messages", in Sensory Communication, MIT Press (1961), 217–234,
https://doi.org/10.7551/mitpress/9780262518420.003.0013;
H. B. Barlow, "Unsupervised learning", Neural Computation 1(3) (1989), 295–311,
https://doi.org/10.1162/neco.1989.1.3.295;
S. Watanabe, "Information theoretical analysis of multivariate correlation",
IBM Journal of Research and Development 4(1) (1960), 66–82,
https://doi.org/10.1147/rd.41.0066. -/
@[nolint unusedArguments]
noncomputable def totalCorrelation (N : ℕ) (hN : 1 ≤ N)
    (E : Fin N → Type*) [∀ i, MeasurableSpace (E i)]
    (P : Measure (∀ i, E i)) [IsProbabilityMeasure P] :
    { R : ℝ≥0∞ // R = klDiv P (Measure.pi (fun i => P.map (fun y => y i))) } :=
  ⟨klDiv P (Measure.pi (fun i => P.map (fun y => y i))), rfl⟩

end WantedExt.Biology.TotalCorrelationWanted
