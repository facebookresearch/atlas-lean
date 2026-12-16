/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.EnzymeConstraints
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for enzyme-pool constraints

One pool bounds one reaction. Two copies of its normalized mode have the same cost, so the
coefficient optimum is not unique even though the optimal flux is. Only the vertices are sparse.
-/

namespace DomainsTest.Biology.Dynamics.EnzymeConstraints

open WantedExt.Biology.ElementaryModesWanted WantedExt.Biology.EnzymeConstraintsWanted

private def model : EnzymeModel 0 0 1 Unit Unit where
  N := 0
  kcat _ := 2
  saturation _ _ _ := 1
  weight _ _ := 2
  kcat_pos _ := by norm_num
  saturation_pos _ _ _ := by norm_num
  weight_nonneg _ _ := by norm_num

private def modes (_ : Fin 2) : Fin 1 → ℝ := 1

private theorem optimal_one : IsOptimal model () () 1 (fun _ => 1 / 2) := by
  refine ⟨⟨⟨by simp [model], by simp⟩, by norm_num, by norm_num [model], by norm_num [model]⟩, ?_⟩
  intro _ v e hf
  have hbudget := hf.2.2.2 0
  have hr := hf.2.2.1 0
  simp [model] at hbudget hr
  change v 0 ≤ 1
  linarith

private theorem mode_cost_one (i k) : modeCost model () () modes i k = 1 := by
  norm_num [modeCost, model, modes]

private theorem unit_elementary (i : Fin 2) :
    IsElementaryMode (fluxCone model.N Set.univ) (modes i) := by
  refine ⟨⟨by simp [model], by simp [modes]⟩, one_ne_zero, ?_⟩
  intro w _ hw hs
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  apply hs.not_ge
  intro k _
  exact (Subsingleton.elim (α := Fin 1) j k) ▸ hj

-- Both indices of the midpoint are positive. The public theorem gives a different optimal
-- realization with at most one positive coefficient, not sparsity of this midpoint.
example :
    let d := modeCost model () () modes
    let mid : Fin 2 → ℝ := fun _ => 1 / 2
    IsLPOptimal d mid ∧ mid ∉ (coefficientPolyhedron d).extremePoints ℝ ∧
      ∃ c, IsLPOptimal d c ∧ (∑ i, c i) = 1 ∧ (positiveSupport c).card ≤ 1 := by
  dsimp only
  let U : Fin 0 → Fin 1 → ℝ := Fin.elim0
  have thm := optimalFlux_uses_at_most_enzymeConstraints 0 0 1 2 0 Unit Unit model () modes U
    (fun i => ⟨unit_elementary i, rfl⟩) (fun i => i.elim0) (by
      intro v hv
      refine ⟨![v 0, 0], 0, ?_, fun _ => le_rfl, ?_⟩
      · simpa [Fin.forall_fin_two] using hv.2 0 (Set.mem_univ _)
      · ext j
        simp [modeCombination, modes, Fin.sum_univ_two, Subsingleton.elim (α := Fin 1) j 0])
    ⟨(), _, _, optimal_one⟩
  have hm : IsLPOptimal (modeCost model () () modes) (fun _ => 1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num [mode_cost_one, Fin.sum_univ_two]⟩, fun z hz => ?_⟩
    simpa [mode_cost_one, Fin.sum_univ_two] using hz.2 0
  refine ⟨hm, fun he => ?_, ?_⟩
  · have h := (thm.2.1 () _ hm he).1
    norm_num [positiveSupport] at h
  · obtain ⟨c, hc, he, hsum, _⟩ := thm.1 () _ _ optimal_one
    exact ⟨c, hc, hsum, (thm.2.1 () c hc he).1⟩

end DomainsTest.Biology.Dynamics.EnzymeConstraints
