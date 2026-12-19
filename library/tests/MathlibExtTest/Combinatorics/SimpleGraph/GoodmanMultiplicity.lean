/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GoodmanMultiplicity
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.IntervalCases

open SimpleGraph Finset

-- The cases 6, 7, 9 exercise the even, 3 modulo 4, and 1 modulo 4 formulas.
private noncomputable abbrev counts (n : ℕ) :=
  Set.range fun G : SimpleGraph (Fin n) => (G.cliqueSet 3).ncard + (Gᶜ.cliqueSet 3).ncard

example : IsLeast (counts 6) 2 ∧ IsLeast (counts 7) 4 ∧ IsLeast (counts 9) 12 :=
  ⟨goodman_monochromaticTriangle_cases 6, goodman_monochromaticTriangle_cases 7,
    goodman_monochromaticTriangle_cases 9⟩

-- A concrete optimal coloring of K₇: start from the red seven-cycle, then add three disjoint
-- red chords. All red degrees are three except at vertex six, where the degree is two.
private abbrev red : SimpleGraph (Fin 7) := cycleGraph 7 ⊔ edge 0 3 ⊔ edge 1 4 ⊔ edge 2 5

example : (red.cliqueSet 3).ncard + (redᶜ.cliqueSet 3).ncard = 4 := by
  have d (i : Fin 7) : red.degree i = if i = 6 then 2 else 3 := by
    revert i
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, red, sup_adj, edge_adj]
    decide +kernel
  have h := red.monochromaticTriangle_degree_identity
  simp only [degree_compl, Fintype.card_fin, d] at h
  have wedge : (∑ i : Fin 7, (if i = 6 then 2 else 3) * (7 - 1 - (if i = 6 then 2 else 3))) =
      (62 : ℕ) := by decide
  rw [wedge, show (7 : ℕ).choose 3 = 35 by decide] at h
  simp only [← Set.ncard_coe_finset (red.cliqueFinset 3),
    ← Set.ncard_coe_finset (redᶜ.cliqueFinset 3), coe_cliqueFinset] at h
  omega

-- At seven vertices no regular red graph attains the minimum. This detects the parity
-- correction, rather than assuming an extremizer with perfectly balanced degrees.
example (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] {k : ℕ} (reg : ∀ i, G.degree i = k) :
    (G.cliqueSet 3).ncard + (Gᶜ.cliqueSet 3).ncard ≠ 4 := by
  intro eq
  have h := G.monochromaticTriangle_degree_identity
  simp only [← Set.ncard_coe_finset (G.cliqueFinset 3), ← Set.ncard_coe_finset (Gᶜ.cliqueFinset 3),
    coe_cliqueFinset, eq, degree_compl, reg, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul] at h
  have bound := G.degree_lt_card_verts 0
  rw [reg, Fintype.card_fin] at bound
  interval_cases k <;> contradiction

-- An attained minimum over Mathlib's complete-graph edge colorings, not just over red graphs.
example (n : ℕ) : IsLeast (Set.range fun C : TopEdgeLabeling (Fin n) (Fin 2) ↦
    ((C.labelGraph 1).cliqueSet 3).ncard + ((C.labelGraph 0).cliqueSet 3).ncard)
    (n.choose 3 - n * ((n - 1) ^ 2 / 4) / 2) := by
  classical
  obtain ⟨⟨G, hG⟩, hle⟩ := goodman_monochromaticTriangle_min n
  constructor
  · exact ⟨G.toTopEdgeLabeling, by simpa using hG⟩
  · rintro _ ⟨C, rfl⟩
    have hc : (C.labelGraph 1)ᶜ = C.labelGraph 0 := by
      rw [← toTopEdgeLabeling_labelGraph_compl (C.labelGraph 1), C.labelGraph_toTopEdgeLabeling]
    exact hle ⟨C.labelGraph 1, by dsimp only; rw [hc]⟩
