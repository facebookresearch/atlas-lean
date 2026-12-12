/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.TwoPopulationSCN
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-population phase model of the suprachiasmatic nucleus

The light-sensing fraction of equal clusters, the drift of a one-neuron ventral cluster with no
coupling, and the model predicate as its defining conditions.
-/

namespace DomainsTest.Biology.Physiology.TwoPopulationSCN

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.TwoPopulationSCNWanted
open scoped NNReal

example : lightFraction 1 1 = 1 / 2 := by
  norm_num [lightFraction]

example (ω θ : Fin ((1 : ℕ+) : ℕ) ⊕ Fin ((1 : ℕ+) : ℕ) → ℝ) (k : Fin ((1 : ℕ+) : ℕ)) :
    phaseDrift 1 1 0 0 0 0 ω θ (.inl k) = ω (.inl k) := by
  simp [phaseDrift]

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mv Md : ℕ+) (Kvv Kdv Kdd Kvd ω₀v ω₀d : ℝ) (D γ : ℝ≥0)
    (ω : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → Ω → ℝ)
    (B : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ≥0 → Ω → ℝ)
    (φ : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ≥0 → Ω → ℝ)
    (h : (two_population_phase_model Ω P Mv Md Kvv Kdv Kdd Kvd ω₀v ω₀d D γ ω B).1 φ) :
    0 < γ :=
  ((two_population_phase_model Ω P Mv Md Kvv Kdv Kdd Kvd ω₀v ω₀d D γ ω B).2 φ |>.1 h).1

end DomainsTest.Biology.Physiology.TwoPopulationSCN
