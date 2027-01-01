/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7
import Mathlib.Data.Rat.Denumerable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

/-! # Tests for the positive answer to Kourovka Problem 10.7 -/

namespace MathlibExtTest.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7

open MathlibExt.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7Wanted
open Filter
open scoped _root_.Topology

example : countableGroupTopologyStrengthening := countableGroupTopologyStrengthening_holds

-- A discrete group is always complete, so the theorem has to ask for a non-discrete topology.
example {G : Type*} [Group G] [t : TopologicalSpace G] [DiscreteTopology G] :
    IsRaikovComplete t := by
  intro F hF h
  obtain ⟨A, hA, hA1⟩ := h {1} (by simp)
  obtain ⟨a, ha⟩ := hF.nonempty_of_mem hA
  refine ⟨a, ?_⟩
  rw [nhds_discrete, le_pure_iff]
  filter_upwards [hA] with b hb
  exact (inv_mul_eq_one.1 (hA1 a ha b hb).1).symm

-- The usual topology on `ℚ` is not complete: the traces on `ℚ` of the neighbourhoods of `√2` form a
-- Cauchy filter with no rational limit.
theorem not_isRaikovComplete_rat :
    ¬ IsRaikovComplete (inferInstance : TopologicalSpace (Multiplicative ℚ)) := by
  intro h
  let F : Filter ℚ := comap (↑) (𝓝 √2)
  have hF : F.NeBot := Rat.isDenseEmbedding_coe_real.comap_nhds_neBot _
  obtain ⟨q, hq⟩ := h F hF fun U hU => by
    obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 (show U ∈ 𝓝 (0 : ℚ) from hU)
    refine ⟨_, preimage_mem_comap (Metric.ball_mem_nhds _ (half_pos hε)),
      fun (x : ℚ) hx (y : ℚ) hy => ?_⟩
    have hxy : |(y : ℝ) - x| < ε := (dist_triangle_right _ _ √2).trans_lt
      (by linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy])
    have hxyU : y - x ∈ U := hU (by simpa [Rat.dist_eq] using hxy)
    exact ⟨show -x + y ∈ U by rwa [neg_add_eq_sub], show y + -x ∈ U by rwa [← sub_eq_add_neg]⟩
  have hlim : Tendsto ((↑) : ℚ → ℝ) F (𝓝 (q.toAdd : ℝ)) :=
    (Rat.continuous_coe_real.tendsto q.toAdd).mono_left hq
  exact irrational_sqrt_two ⟨q.toAdd, tendsto_nhds_unique hlim tendsto_comap⟩

-- On `ℚ` this gives a complete non-discrete group topology strictly finer than the usual one.
example : ∃ σ : GroupTopology (Multiplicative ℚ),
    σ.toTopologicalSpace < (inferInstance : TopologicalSpace (Multiplicative ℚ)) ∧ σ ≠ ⊥ ∧
      IsRaikovComplete σ.toTopologicalSpace := by
  have : Countable (Multiplicative ℚ) := inferInstanceAs (Countable ℚ)
  let τ : GroupTopology (Multiplicative ℚ) := ⟨inferInstance, inferInstance⟩
  have hτ : τ ≠ ⊥ := fun h => by
    have : DiscreteTopology ℚ := ⟨congrArg GroupTopology.toTopologicalSpace h⟩
    exact not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)
  obtain ⟨σ, hσ, hσ1, hσc⟩ := countableGroupTopologyStrengthening_holds _ τ
    (inferInstanceAs (T2Space ℚ)) (inferInstanceAs (FirstCountableTopology ℚ)) hτ
  exact ⟨σ, lt_of_le_of_ne hσ fun h => not_isRaikovComplete_rat (h ▸ hσc), hσ1, hσc⟩

end MathlibExtTest.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7
