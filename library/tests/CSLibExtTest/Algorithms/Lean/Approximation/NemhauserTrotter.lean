/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Approximation.NemhauserTrotter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open SimpleGraph Finset
open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

-- A triangle 012, joined at 0 to vertex 3, which has two private leaves 4 and 5.
-- There is a genuine non-bipartite residual graph, a forced choice and discarded leaves.
private abbrev g := fromRel (fun i j : Fin 6 => (i < 3 ∧ j < 3) ∨
  (i = 3 ∧ (j = 0 ∨ j = 4 ∨ j = 5)))
private def q (v : Fin 6) : ℚ := if v < 3 then 1 / 2 else if v = 3 then 1 else 0
private noncomputable abbrev x (v : Fin 6) : ℝ := q v
private abbrev original : Finset (Fin 6) := {0, 1, 4, 5}
private abbrev fixedCover : Finset (Fin 6) := {0, 1, 3}

private lemma opt : IsOptimalFractionalCover (g.edgeFinset.image Sym2.toFinset) (fun _ => 1) x := by
  refine ⟨(fractionalCover_edgeFinset_iff g).mpr ⟨?_, ?_⟩, fun y hy => ?_⟩
  · intro v; exact_mod_cast (by decide +kernel : ∀ v, 0 ≤ q v ∧ q v ≤ 1) v
  · intro u v adj; exact_mod_cast (by decide +kernel : ∀ u v, g.Adj u v → 1 ≤ q u + q v) u v adj
  · have ⟨box, edge⟩ := (fractionalCover_edgeFinset_iff g).mp hy
    have a := edge 0 1 (by decide); have b := edge 0 2 (by decide); have c := edge 1 2 (by decide)
    have d := edge 3 4 (by decide)
    norm_num [dotProduct, Fin.sum_univ_succ, x, q]
    linarith [(box 5).1]

-- LP cost 5/2, best integral cost 3. Pinning a four-vertex cover drops its two leaves
-- and adds their center, retaining the original choices on the triangle.
private theorem mixed_costs : dotProduct (fun _ : Fin 6 => (1 : ℝ)) x = 5 / 2 ∧
    g.IsVertexCover ↑fixedCover ∧ coverWeight (fun _ => 1) fixedCover = 3 ∧
    coverWeight (fun _ => 1) original = 4 ∧ g.minVertexCoverWeight (fun _ => (1 : ℝ)) = 3 := by
  have hc : g.IsVertexCover ↑original := by unfold SimpleGraph.IsVertexCover; decide +kernel
  have norm := g.vertexCover_pin_optimal opt original hc
  have eq : (univ.filter (fun v => x v = 1)) ∪ original.filter (fun v => x v ≠ 0) = fixedCover := by
    ext v; fin_cases v <;> norm_num [x, q, original, fixedCover]
  rw [eq] at norm
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_succ, x, q], norm.1, by norm_num [coverWeight,
    fixedCover], by norm_num [coverWeight, original], le_antisymm ?_ ?_⟩
  · have le := inf'_le (fun C => ∑ _ ∈ C, (1 : ℝ)) ((g.mem_vertexCoverFinsets).mpr norm.1)
    simpa [minVertexCoverWeight, fixedCover] using le
  · apply le_inf'; intro C hc
    have lower : ∀ S : Finset (Fin 6), S ∈ g.vertexCoverFinsets → 3 ≤ S.card := by decide +kernel
    simpa using (show (3 : ℝ) ≤ C.card by exact_mod_cast lower C hc)

-- A non-half-integral optimum on the edge 01 with a negative-cost isolated vertex 2.
-- Pinning must add the isolate, but cannot change which endpoint was originally chosen.
private abbrev edgeIso := fromRel (fun i j : Fin 3 => i = 0 ∧ j = 1)
private noncomputable def costs (i : Fin 3) : ℝ := if i = 2 then -2 else 1
private noncomputable def frac (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 1

private lemma nonHalf : IsOptimalFractionalCover (edgeIso.edgeFinset.image Sym2.toFinset)
    costs frac := by
  refine ⟨(fractionalCover_edgeFinset_iff edgeIso).mpr ⟨?_, ?_⟩, fun y hy => ?_⟩
  · intro i; fin_cases i <;> norm_num [frac]
  · intro i j e; fin_cases i <;> fin_cases j <;> norm_num [frac]; exact absurd e (by decide)
  · obtain ⟨box, edge⟩ := (fractionalCover_edgeFinset_iff edgeIso).mp hy
    norm_num [dotProduct, costs, frac, Fin.sum_univ_succ]
    linarith [edge 0 1 (by decide), (box 2).2]

example : (frac 0 ≠ 0 ∧ frac 0 ≠ 1 / 2 ∧ frac 0 ≠ 1) ∧
    edgeIso.IsVertexCover (↑({1, 2} : Finset (Fin 3))) ∧
    coverWeight costs {1, 2} < coverWeight costs {1} := by
  have hc : edgeIso.IsVertexCover ↑({1} : Finset (Fin 3)) := by
    unfold SimpleGraph.IsVertexCover; decide +kernel
  have norm := edgeIso.vertexCover_pin_optimal nonHalf {1} hc
  have eq : (univ.filter fun i => frac i = 1) ∪ ({1} : Finset (Fin 3)).filter (frac · ≠ 0) =
      {1, 2} := by ext i; fin_cases i <;> norm_num [frac]
  rw [eq] at norm; exact ⟨by norm_num [frac], norm.1, by norm_num [coverWeight, costs]⟩

-- Read the LP certificate on its own induced residual graph: the triangle has
-- minimum fractional cost 3/2 and minimum integral cost 2, not the same value.
example : let R := univ.filter fun v => x v = 1 / 2
    let H := g.induce (R : Set (Fin 6))
    IsOptimalFractionalCover (H.edgeFinset.image Sym2.toFinset) (fun _ => 1) (fun _ => 1 / 2) ∧
      dotProduct (fun _ : R => (1 : ℝ)) (fun _ => 1 / 2) = 3 / 2 ∧
        H.minVertexCoverWeight (fun _ => (1 : ℝ)) = 2 := by
  classical
  have halfInt : ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 := by intro v; fin_cases v <;> norm_num [x, q]
  refine ⟨g.optimal_halfIntegral_residual opt halfInt, ?_, ?_⟩
  · have h : (univ.filter fun v => x v = 1 / 2) = ({0, 1, 2} : Finset (Fin 6)) := by
      ext v; fin_cases v <;> norm_num [x, q]
    simp only [dotProduct, one_mul, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, h]
    norm_num
  · have eq := (g.nemhauserTrotter_minWeight opt halfInt).1
    have h : (univ.filter fun v => x v = 1) = ({3} : Finset (Fin 6)) := by
      ext v; fin_cases v <;> norm_num [x, q]
    rw [mixed_costs.2.2.2.2, h] at eq
    simp only [coverWeight, sum_singleton] at eq; linarith

-- The cardinality bound can be tight for a selected optimum: on two disjoint
-- edges the all-half LP solution retains four vertices at budget two.
private abbrev twoEdges := fromRel (fun u v : Fin 4 => u / 2 = v / 2)
example : IsOptimalFractionalCover (twoEdges.edgeFinset.image Sym2.toFinset)
    (fun _ => 1) (fun _ => 1 / 2) ∧
    twoEdges.IsVertexCover ↑({0, 2} : Finset (Fin 4)) ∧
    Fintype.card (Fin 4) = 2 * ({0, 2} : Finset (Fin 4)).card := by
  refine ⟨⟨(fractionalCover_edgeFinset_iff _).mpr (by norm_num), fun y hy => ?_⟩,
    by unfold SimpleGraph.IsVertexCover; decide +kernel, by decide⟩
  have edge := ((fractionalCover_edgeFinset_iff twoEdges).mp hy).2
  norm_num [dotProduct, Fin.sum_univ_succ]; linarith [edge 0 1 (by decide), edge 2 3 (by decide)]

-- Empty input is a yes-instance at budget zero, including under kernel reduction.
example : ∃ A R : Finset (Fin 0), A.card = 0 ∧ R.card = 0 ∧
    ∃ D : Finset R, ((⊥ : SimpleGraph (Fin 0)).induce (R : Set (Fin 0))).IsVertexCover ↑D ∧
      D.card = 0 := by
  -- On no vertices the zero vector is a half-integral optimum of the relaxation.
  obtain ⟨_, h⟩ := nemhauserTrotter_kernel (⊥ : SimpleGraph (Fin 0)) (x := fun _ => 0)
    ⟨(fractionalCover_edgeFinset_iff _).mpr ⟨fun v => v.elim0, fun u => u.elim0⟩,
      fun _ _ => by simp [dotProduct]⟩ (fun v => v.elim0)
  obtain ⟨a, r, D, hd, d⟩ := (h 0).mp ⟨∅, by simp, by simp⟩
  refine ⟨_, _, Nat.le_zero.mp a, ?_, D, hd, ?_⟩ <;> omega
