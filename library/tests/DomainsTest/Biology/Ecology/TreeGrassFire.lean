/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.TreeGrassFire
import Mathlib.Tactic.NormNum

/-!
# Tests for tree–grass biomass under random fires

The model with unit growth rates, fire intensity `λ(w, g) = g` and fires that destroy half of the
trees and half of the grass. The hypotheses of the theorem are satisfied by the uniform density and
by initial states with and without grass.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open WantedExt.Biology.Ecology.TreeGrassFireWanted

namespace DomainsTest.Biology.Ecology.TreeGrassFire

private noncomputable def model : Params where
  rw := 1
  rg := 1
  lam z := z.2
  Mw := 1 / 2
  Mg := 1 / 2
  rw_pos := one_pos
  rg_pos := one_pos
  lam_cont := continuous_snd.continuousOn
  lam_bounded := ⟨1, fun w g _ _ hg0 hg1 => by rwa [abs_of_nonneg hg0]⟩
  lam_nonneg _ _ _ _ hg0 _ := hg0
  lam_zero _ _ _ := rfl
  lam_pos _ _ _ _ hg0 _ := hg0
  Mw_mem := by norm_num
  Mg_mem := by norm_num

example : model.jump (1, 1) = (1 / 2, 1 / 2) := by norm_num [Params.jump, model]

-- The flow fixes the tree-only equilibrium and the empty state.
example (t : ℝ) : model.savannaFlow t (1, 0) = (1, 0) := by
  rw [Params.savannaFlow_of_mem _ _ (by simp [stateSpace])]
  simp [Params.tree, Params.treeDen, Params.grass]

-- Without trees, a process started with grass exists, stays without trees and keeps grass.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞) (π : ℝ → ℝ × ℝ → ℝ × ℝ),
    model.IsSavannaPDMP P ξ fire π (Measure.dirac (0, 1 / 2)) ∧
      ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (ξ t ω).1 = 0) ∧ ∀ t : ℝ≥0, 0 < (ξ t ω).2 := by
  obtain ⟨π, -, hex, -, -, -, -, -, htree⟩ := Params.tree_grass_fire.{0, 0, 0, 0, 0, 0, 0} model
  obtain ⟨Ω, mΩ, P, hP, ξ, fire, h⟩ := hex (0, 1 / 2) (by norm_num [stateSpace])
  exact ⟨Ω, mΩ, P, hP, ξ, fire, π, h, htree P ξ fire (1 / 2) (by norm_num) (by norm_num) h⟩

-- The uniform density on `(0,1]^2` is a probability density.
private lemma isDensity_uniform : IsDensity densityMeasure (Lp.const 1 densityMeasure 1) := by
  refine ⟨(Lp.coeFn_const 1 densityMeasure (1 : ℝ)).mono fun z hz => ?_, ?_⟩
  · rw [hz]
    exact zero_le_one
  · have h : densityMeasure Set.univ = 1 := by
      rw [densityMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, densitySpace,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp
    rw [Lp.norm_const' _ _ _ one_ne_zero ENNReal.one_ne_top, measureReal_def, h]
    simp

-- The process started from the uniform density exists, and its law at time `t` has a probability
-- density.
example (t : ℝ≥0) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℝ≥0 → Ω → ℝ × ℝ)
    (f : Lp ℝ 1 densityMeasure), IsDensity densityMeasure f ∧
      P.map (ξ t) = densityMeasure.withDensity fun z => ENNReal.ofReal (f z) := by
  obtain ⟨π, -, -, hex, ⟨Pops, hPops, -, hlaw⟩, -⟩ :=
    Params.tree_grass_fire.{0, 0, 0, 0, 0, 0, 0} model
  obtain ⟨Ω, mΩ, P, hP, ξ, fire, h⟩ := hex _ isDensity_uniform
  exact ⟨Ω, mΩ, P, ξ, Pops t _, hPops.1 t _ isDensity_uniform,
    hlaw _ isDensity_uniform P ξ fire h t⟩

end DomainsTest.Biology.Ecology.TreeGrassFire
