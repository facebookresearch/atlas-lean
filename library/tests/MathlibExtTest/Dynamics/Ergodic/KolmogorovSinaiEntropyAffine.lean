/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

namespace MathlibExtTest.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

variable {α : Type*} [MeasurableSpace α]

-- On a probability space, a measure-preserving map and a measurable left inverse of it have the
-- same entropy.
example (μ : Measure α) [IsProbabilityMeasure μ] {T S : α → α} (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) (hST : ∀ x, S (T x) = x) : ksEntropy μ S = ksEntropy μ T :=
  ksEntropy_eq_of_leftInverse hT hS hST

-- The entropy of a convex combination of invariant measures is the combination of the entropies.
example {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {T : α → α} (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hμ : μ = a • ν₁ + b • ν₂) :
    ksEntropy μ T = a * ksEntropy ν₁ T + b * ksEntropy ν₂ T :=
  le_antisymm (ksEntropy_convex_le h1 h2 ha hb hab hμ) (ksEntropy_concave_ge h1 h2 hab hμ)

-- The entropy relative to the trivial partition is at most its one-step entropy.
example (μ : Measure α) [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ) :
    entropyRel μ T (fun _ : Fin 1 ↦ (Set.univ : Set α)) ≤
      ENNReal.ofReal (partitionEntropy μ (iterateJoin T (fun _ : Fin 1 ↦ (Set.univ : Set α)) 1) /
        ((1 : ℕ) : ℝ)) :=
  entropyRel_le_ofReal_div hT
    ⟨fun _ ↦ MeasurableSet.univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by rw [Set.iUnion_const, Set.compl_univ, measure_empty]⟩ one_ne_zero

end MathlibExtTest.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
