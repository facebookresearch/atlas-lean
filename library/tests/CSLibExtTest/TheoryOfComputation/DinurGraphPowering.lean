/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.DinurGraphPowering

/-!
# Tests for Dinur's amplification lemma for graph powering

An instance of `DinurGraphPowering.dinur_graph_powering` on a non-degenerate constraint graph.
The graph has two vertices; port `0` is a self-loop and port `1` the edge to the other vertex,
so the adjacency matrix is the all-ones matrix. It kills every vector orthogonal to the
constants, so `λ = 1 < 2 = d` is a spectral bound. Over a one-letter alphabet the constraints
on the edges between the two vertices are unsatisfiable, so `UNSAT(G) ≥ 1/4`. The lemma then
gives `UNSAT(G^t) > 0` for every `t ≥ 1`, and the explicit bound
`UNSAT(G^t) ≥ β₂ √t / t` once `t ≥ 4`, in the regime where `1/t` is the smaller term of the
minimum.
-/

namespace CSLibExtTest.TheoryOfComputation.DinurGraphPowering

open _root_.DinurGraphPowering MathlibExt.Combinatorics

/-- Two vertices: port `0` is a self-loop and port `1` leads to the other vertex. -/
def twoRot : RotationMap (Fin 2) (Fin 2) where
  rot p := (if p.2 = 0 then p.1 else p.1.rev, p.2)
  rot_rot p := by revert p; decide

/-- The constraints on the self-loops always hold; those between the two vertices never do. -/
def twoGraph : ConstraintGraph (Fin 2) 2 (Fin 1) where
  graph := twoRot
  constraint e _ _ := e.2 = 0
  constraint_reverse _ _ _ := Iff.rfl

lemma twoGraph_loops : ∀ v : Fin 2, ∃ i : Fin 2, (twoGraph.graph.rot (v, i)).1 = v :=
  fun v => ⟨0, by simp [twoGraph, twoRot]⟩

lemma twoGraph_spectral :
    SpectralExpander.IsSpectralBound twoGraph.graph.adjMatrix 1 := by
  intro x hx
  have h0 : twoGraph.graph.adjMatrix.mulVec x = 0 := by
    funext v
    rw [RotationMap.adjMatrix_mulVec_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_two] at hx
    fin_cases v <;> simp [twoGraph, twoRot, Fin.sum_univ_two] <;> linarith
  rw [h0]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, one_pow, one_mul]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma twoGraph_unsat_pos : 1 / 4 ≤ unsat twoGraph := by
  classical
  unfold unsat minimumViolationFraction
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  have hone : ∀ s : Finset (Fin 2 × Fin 2), ((0 : Fin 2), (1 : Fin 2)) ∈ s → (1 : ℝ) ≤ s.card :=
    fun s hs => by exact_mod_cast Finset.card_pos.mpr ⟨_, hs⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (by norm_num) (hone _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
  simp [twoGraph]

/-- Powering preserves unsatisfiability: every positive power of the two-vertex graph is
unsatisfiable. -/
example : ∀ t : ℕ, 1 ≤ t → 0 < poweredUnsat twoGraph t := by
  obtain ⟨β₂, hβ₂, h⟩ := dinur_graph_powering 2 1 1 one_pos (by norm_num)
  intro t ht
  have hle := h t ht (Fin 2) (Fin 1) (by simp) twoGraph twoGraph_loops twoGraph_spectral
  refine lt_of_lt_of_le ?_ hle
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hu := twoGraph_unsat_pos
  exact mul_pos (mul_pos hβ₂ (Real.sqrt_pos.mpr htR)) (lt_min (by linarith) (by positivity))

/-- For `t ≥ 4` the minimum is `1/t`, and the lemma gives `UNSAT(G^t) ≥ β₂ √t / t`. -/
example : ∃ β₂ : ℝ, 0 < β₂ ∧ ∀ t : ℕ, 4 ≤ t →
    β₂ * Real.sqrt t / t ≤ poweredUnsat twoGraph t := by
  obtain ⟨β₂, hβ₂, h⟩ := dinur_graph_powering 2 1 1 one_pos (by norm_num)
  refine ⟨β₂, hβ₂, fun t ht => ?_⟩
  have hle := h t (by omega) (Fin 2) (Fin 1) (by simp) twoGraph twoGraph_loops twoGraph_spectral
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hmin : min (unsat twoGraph) (1 / (t : ℝ)) = 1 / t := by
    apply min_eq_right
    have hu := twoGraph_unsat_pos
    have : 1 / (t : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) htR
    linarith
  rw [hmin] at hle
  calc β₂ * Real.sqrt t / t = β₂ * Real.sqrt t * (1 / t) := by ring
    _ ≤ _ := hle

end CSLibExtTest.TheoryOfComputation.DinurGraphPowering
