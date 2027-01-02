/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DriftDivisionEvolution
import DomainsTest.Biology.CancerGenomics.DriftDivisionFokkerPlanck

/-! Tests for the closed generator, uniqueness at the empty state, and the population bound. -/

open Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
open DomainsTest.Biology.CancerGenomics.DriftDivisionFokkerPlanck
open WantedExt.Biology.CancerGenomics.DriftDivisionFokkerPlanckWanted

-- The graph closure cannot introduce another derivative at the empty state, even at the
-- extinction threshold of the exponential example.
example {v : StateSpace} (hv : (emptyState, v) ∈ closure (generatorGraph expProduct 1)) : v = 0 := by
  obtain ⟨α, σ, hα, hσ, hd, -⟩ := choose_parameters expProduct zero_lt_one
  have h : Rates expProduct 1 σ α := ⟨zero_lt_one, hσ, hα, hd⟩
  exact h.single_valued _ _ _ hv (subset_closure (emptyState_mem_generatorGraph 1))

-- At any positive death rate, a classical trajectory from the empty state is stationary.
example {m t : ℝ} (hm : 0 < m) {g : ℝ → StateSpace} (h₀ : g 0 = emptyState)
    (hg : IsClassicalSolution expProduct m g) (ht : 0 ≤ t) : g t = emptyState := by
  obtain ⟨α, σ, hα, hσ, hd, -⟩ := choose_parameters expProduct hm
  have h : Rates expProduct m σ α := ⟨hm, hσ, hα, hd⟩
  have hp := subset_closure (emptyState_mem_generatorGraph m)
  let x : symmetricSpace := ⟨emptyState, (closure_properties hm hp).1⟩
  have hc : IsClassicalSolution expProduct m (fun _ => emptyState) :=
    ⟨fun _ => 0, continuousOn_const, fun _ _ => ⟨hasDerivWithinAt_const _ _ _, hp⟩⟩
  exact (h.unique (x := x) h₀ hg ht).trans (h.unique (x := x) rfl hc ht).symm

-- Above the stability threshold the honest solution has a uniform finite bound on
-- the scaled expected population, including at the initial time.
example (G : DaughterDensity) {b β m : ℝ} (hb : 0 < b) (hβ : 3 ≤ β) (hG : G.DecayBound b β)
    (hm : stabilityThreshold G b β < m) {x : StateSpace} (hx : IsInitialDensity m x) :
    ∃ f : ℝ → StateSpace, f 0 = x ∧ IsClassicalSolution G m f ∧
      (∀ t : ℝ, 0 ≤ t → IsPositive (f t) ∧ ‖f t‖ = 1) ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ C : ENNReal, C < ⊤ ∧
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal σ * expectedSize (f t) ≤ C := by
  obtain ⟨hm₀, hm₁⟩ := max_lt_iff.mp hm
  obtain ⟨-, honest, stable⟩ := honest_wellPosed_and_weightedBound G hb hβ hG hm₀
  obtain ⟨f, h₀, hf, hp, -⟩ := honest x hx
  obtain ⟨α, hα, σ, hσ, hw⟩ := stable hm x hx f h₀ hf fun t ht => (hp t ht).1
  have hpos := G.extinctionThreshold_spec.1.trans hm₁
  refine ⟨f, h₀, hf, hp, σ, hσ, weightedNorm σ α x, weightedNorm_lt_top hpos hα.le hx.1.2, ?_⟩
  intro t ht
  refine (expectedSize_le_weightedNorm hσ.le α _).trans ?_
  rcases ht.eq_or_lt with rfl | ht
  · rw [h₀]
  · exact hw t ht
