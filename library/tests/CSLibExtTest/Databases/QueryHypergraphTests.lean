/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.QueryHypergraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Tests for query hypergraphs, fractional vertex covers and fractional edge packings -/

namespace CSLibExtTest.Databases.QueryHypergraph

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Helper: if `v` is a fractional vertex cover and `u` is a fractional edge packing with equal
total weight `t`, then `t` is the unique value satisfying `IsLeast`/`IsGreatest`. -/
private lemma eq_of_cover_and_packing {Q : Query} {τ t : ℝ}
    (hτ : IsLeast Q.fractionalVertexCoverValues τ ∧ IsGreatest Q.fractionalEdgePackingValues τ)
    (v : ℕ → ℝ) (hv : Q.IsFractionalVertexCover v)
    (hv_sum : ∑ x ∈ Q.hypergraphVertices, v x = t)
    (u : Q.atoms → ℝ) (hu : Q.IsFractionalEdgePacking u)
    (hu_sum : ∑ a : Q.atoms, u a = t) : τ = t := by
  have hle : τ ≤ t := hτ.1.2 ⟨v, hv, hv_sum.symm⟩
  have hge : t ≤ τ := hτ.2.2 ⟨u, hu, hu_sum.symm⟩
  exact le_antisymm hle hge

/-! ## Examples from Beame, Koutris and Suciu (PODS 2013) -/

/-- The 2-path query `L₂(x, y, z) = S₁(x, y), S₂(y, z)` (p. 2): `τ*(L₂) = 1`. -/
private def queryL2 : Query :=
  ⟨[.var 0, .var 1, .var 2],
    [(1, [.var 0, .var 1]), (2, [.var 1, .var 2])]⟩

private def schemaBinary2 : Schema :=
  ⟨{1, 2}, fun _ => 2⟩

example :
    (Query.fractionalVertexCoverNumber schemaBinary2 queryL2
      ⟨by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)).val = 1 := by
  have hspec := (Query.fractionalVertexCoverNumber schemaBinary2 queryL2
    ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)).property
  -- Optimal vertex cover `(0, 1, 0)` on `(x, y, z)` and edge packing `(1, 0)` on `(S₁, S₂)`.
  let v : ℕ → ℝ := fun x => if x = 1 then 1 else 0
  let u : queryL2.atoms → ℝ := fun a => if a.val.1 = 1 then 1 else 0
  have hV : queryL2.hypergraphVertices = {0, 1, 2} := by decide
  have hA : queryL2.atoms = {(1, [.var 0, .var 1]), (2, [.var 1, .var 2])} := by decide
  refine eq_of_cover_and_packing hspec v ?_ ?_ u ?_ ?_
  · refine ⟨fun x _ => by dsimp [v]; split_ifs <;> norm_num, fun a => ?_⟩
    have ha : a.val ∈ ({(1, [.var 0, .var 1]), (2, [.var 1, .var 2])} : Finset _) :=
      hA ▸ a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · have he : queryL2.hypergraphEdges a = {0, 1} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : queryL2.hypergraphEdges a = {1, 2} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
  · rw [hV]; simp [v]
  · refine ⟨fun a => by dsimp [u]; split_ifs <;> norm_num, fun x hx => ?_⟩
    rw [hV] at hx
    have hsum : (∑ a : queryL2.atoms, if x ∈ queryL2.hypergraphEdges a then u a else 0) =
        ∑ a ∈ queryL2.atoms, if x ∈ (a.2.flatMap Term.vars).toFinset then
          (if a.1 = 1 then (1 : ℝ) else 0) else 0 := by
      rw [← Finset.sum_coe_sort queryL2.atoms]
      rfl
    rw [hsum, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Term.vars]
  · have hsum : (∑ a : queryL2.atoms, u a) =
        ∑ a ∈ queryL2.atoms, (if a.1 = 1 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort queryL2.atoms]
    rw [hsum, hA]; simp

/-- The triangle query `C₃(x, y, z) = S₁(x, y), S₂(y, z), S₃(z, x)` (p. 2):
genuinely fractional optimum `τ*(C₃) = 3 / 2`. -/
private def queryC3 : Query :=
  ⟨[.var 0, .var 1, .var 2],
    [(1, [.var 0, .var 1]), (2, [.var 1, .var 2]), (3, [.var 2, .var 0])]⟩

private def schemaBinary3 : Schema :=
  ⟨{1, 2, 3}, fun _ => 2⟩

example :
    (Query.fractionalVertexCoverNumber schemaBinary3 queryC3
      ⟨by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)).val = 3 / 2 := by
  have hspec := (Query.fractionalVertexCoverNumber schemaBinary3 queryC3
    ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)).property
  let v : ℕ → ℝ := fun _ => 1 / 2
  let u : queryC3.atoms → ℝ := fun _ => 1 / 2
  have hV : queryC3.hypergraphVertices = {0, 1, 2} := by decide
  have hA : queryC3.atoms =
      {(1, [.var 0, .var 1]), (2, [.var 1, .var 2]), (3, [.var 2, .var 0])} := by decide
  refine eq_of_cover_and_packing hspec v ?_ ?_ u ?_ ?_
  · refine ⟨fun _ _ => by norm_num [v], fun a => ?_⟩
    have ha : a.val ∈ ({(1, [.var 0, .var 1]), (2, [.var 1, .var 2]),
        (3, [.var 2, .var 0])} : Finset _) := hA ▸ a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · have he : queryC3.hypergraphEdges a = {0, 1} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : queryC3.hypergraphEdges a = {1, 2} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : queryC3.hypergraphEdges a = {2, 0} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
  · rw [hV]; simp [v]; norm_num
  · refine ⟨fun _ => by norm_num [u], fun x hx => ?_⟩
    rw [hV] at hx
    have hsum : (∑ a : queryC3.atoms, if x ∈ queryC3.hypergraphEdges a then u a else 0) =
        ∑ a ∈ queryC3.atoms,
          if x ∈ (a.2.flatMap Term.vars).toFinset then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort queryC3.atoms]
      rfl
    rw [hsum, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> (simp [Term.vars]; norm_num)
  · have hsum : (∑ a : queryC3.atoms, u a) = ∑ _a ∈ queryC3.atoms, (1 / 2 : ℝ) := by
      rw [← Finset.sum_coe_sort queryC3.atoms]
    rw [hsum, hA]; simp; norm_num

/-- The 3-path query `L₃(x₁, x₂, x₃, x₄) = S₁(x₁, x₂), S₂(x₂, x₃), S₃(x₃, x₄)` (pp. 4-5):
optimal vertex cover `(0, 1, 1, 0)` (not tight) and optimal edge packing `(1, 0, 1)` (tight),
giving `τ*(L₃) = 2`. -/
private def queryL3 : Query :=
  ⟨[.var 0, .var 1, .var 2, .var 3],
    [(1, [.var 0, .var 1]), (2, [.var 1, .var 2]), (3, [.var 2, .var 3])]⟩

example :
    (Query.fractionalVertexCoverNumber schemaBinary3 queryL3
      ⟨by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)).val = 2 := by
  have hspec := (Query.fractionalVertexCoverNumber schemaBinary3 queryL3
    ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)).property
  let v : ℕ → ℝ := fun x => if x = 1 ∨ x = 2 then 1 else 0
  let u : queryL3.atoms → ℝ := fun a => if a.val.1 = 1 ∨ a.val.1 = 3 then 1 else 0
  have hV : queryL3.hypergraphVertices = {0, 1, 2, 3} := by decide
  have hA : queryL3.atoms =
      {(1, [.var 0, .var 1]), (2, [.var 1, .var 2]), (3, [.var 2, .var 3])} := by decide
  refine eq_of_cover_and_packing hspec v ?_ ?_ u ?_ ?_
  · refine ⟨fun _ _ => by dsimp [v]; split_ifs <;> norm_num, fun a => ?_⟩
    have ha : a.val ∈ ({(1, [.var 0, .var 1]), (2, [.var 1, .var 2]),
        (3, [.var 2, .var 3])} : Finset _) := hA ▸ a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · have he : queryL3.hypergraphEdges a = {0, 1} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : queryL3.hypergraphEdges a = {1, 2} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : queryL3.hypergraphEdges a = {2, 3} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
  · rw [hV]; simp [v]; norm_num
  · refine ⟨fun _ => by dsimp [u]; split_ifs <;> norm_num, fun x hx => ?_⟩
    rw [hV] at hx
    have hsum : (∑ a : queryL3.atoms, if x ∈ queryL3.hypergraphEdges a then u a else 0) =
        ∑ a ∈ queryL3.atoms, if x ∈ (a.2.flatMap Term.vars).toFinset then
          (if a.1 = 1 ∨ a.1 = 3 then (1 : ℝ) else 0) else 0 := by
      rw [← Finset.sum_coe_sort queryL3.atoms]
      rfl
    rw [hsum, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Term.vars]
  · have hsum : (∑ a : queryL3.atoms, u a) =
        ∑ a ∈ queryL3.atoms, (if a.1 = 1 ∨ a.1 = 3 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort queryL3.atoms]
    rw [hsum, hA]; simp; norm_num

/-! ## Semantic edge cases and hypothesis necessity -/

/-- Repeated variables in an atom count once and constants contribute no vertices:
for `Q(x) = S₁(x, x, c)`, `v(x) = 1 / 2` fails to cover the atom and `τ*(Q) = 1`. -/
private def queryRepeatedAndConst : Query :=
  ⟨[.var 0], [(1, [.var 0, .var 0, .const 7])]⟩

private def schemaTernary1 : Schema :=
  ⟨{1}, fun _ => 3⟩

example : ¬ queryRepeatedAndConst.IsFractionalVertexCover (fun _ => 1 / 2) := by
  intro hv
  let a : queryRepeatedAndConst.atoms :=
    ⟨(1, [.var 0, .var 0, .const 7]), by decide⟩
  have hcov := hv.2 a
  have he : queryRepeatedAndConst.hypergraphEdges a = {0} := by decide
  rw [he, Finset.sum_singleton] at hcov
  norm_num at hcov

example :
    (Query.fractionalVertexCoverNumber schemaTernary1 queryRepeatedAndConst
      ⟨by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)).val = 1 := by
  have hspec := (Query.fractionalVertexCoverNumber schemaTernary1 queryRepeatedAndConst
    ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)).property
  let v : ℕ → ℝ := fun _ => 1
  let u : queryRepeatedAndConst.atoms → ℝ := fun _ => 1
  have hV : queryRepeatedAndConst.hypergraphVertices = {0} := by decide
  have hA : queryRepeatedAndConst.atoms = {(1, [.var 0, .var 0, .const 7])} := by decide
  refine eq_of_cover_and_packing hspec v ?_ ?_ u ?_ ?_
  · refine ⟨fun _ _ => zero_le_one, fun a => ?_⟩
    have ha : a.val = (1, [.var 0, .var 0, .const 7]) := by
      have hm : a.val ∈ ({(1, [.var 0, .var 0, .const 7])} : Finset _) := hA ▸ a.property
      exact Finset.mem_singleton.mp hm
    have he : queryRepeatedAndConst.hypergraphEdges a = {0} := by
      simp [Query.hypergraphEdges, ha, Term.vars]
    rw [he]; simp [v]
  · rw [hV]; simp [v]
  · refine ⟨fun _ => zero_le_one, fun x hx => ?_⟩
    rw [hV, Finset.mem_singleton] at hx
    subst hx
    have hsum : (∑ a : queryRepeatedAndConst.atoms,
        if 0 ∈ queryRepeatedAndConst.hypergraphEdges a then u a else 0) =
        ∑ a ∈ queryRepeatedAndConst.atoms,
          if 0 ∈ (a.2.flatMap Term.vars).toFinset then (1 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort queryRepeatedAndConst.atoms]
      rfl
    rw [hsum, hA]; simp [Term.vars]
  · have hsum : (∑ a : queryRepeatedAndConst.atoms, u a) =
        ∑ _a ∈ queryRepeatedAndConst.atoms, (1 : ℝ) := by
      rw [← Finset.sum_coe_sort queryRepeatedAndConst.atoms]
    rw [hsum, hA]; simp

/-- Distinct atoms with the same variable set retain separate indices (`atoms.card = 2`),
and parallel edges still give `τ* = 1`. -/
private def queryParallel : Query :=
  ⟨[.var 0, .var 1], [(1, [.var 0, .var 1]), (2, [.var 0, .var 1])]⟩

example : queryParallel.atoms.card = 2 := by decide

example :
    (Query.fractionalVertexCoverNumber schemaBinary2 queryParallel
      ⟨by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)).val = 1 := by
  have hspec := (Query.fractionalVertexCoverNumber schemaBinary2 queryParallel
    ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)).property
  let v : ℕ → ℝ := fun x => if x = 0 then 1 else 0
  let u : queryParallel.atoms → ℝ := fun _ => 1 / 2
  have hV : queryParallel.hypergraphVertices = {0, 1} := by decide
  have hA : queryParallel.atoms = {(1, [.var 0, .var 1]), (2, [.var 0, .var 1])} := by decide
  refine eq_of_cover_and_packing hspec v ?_ ?_ u ?_ ?_
  · refine ⟨fun _ _ => by dsimp [v]; split_ifs <;> norm_num, fun a => ?_⟩
    have ha : a.val ∈ ({(1, [.var 0, .var 1]), (2, [.var 0, .var 1])} : Finset _) :=
      hA ▸ a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha <;>
    · have he : queryParallel.hypergraphEdges a = {0, 1} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
  · rw [hV]; simp [v]
  · refine ⟨fun _ => by norm_num [u], fun x hx => ?_⟩
    rw [hV] at hx
    have hsum : (∑ a : queryParallel.atoms,
        if x ∈ queryParallel.hypergraphEdges a then u a else 0) =
        ∑ a ∈ queryParallel.atoms,
          if x ∈ (a.2.flatMap Term.vars).toFinset then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort queryParallel.atoms]
      rfl
    rw [hsum, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> (simp [Term.vars]; norm_num)
  · have hsum : (∑ a : queryParallel.atoms, u a) = ∑ _a ∈ queryParallel.atoms, (1 / 2 : ℝ) := by
      rw [← Finset.sum_coe_sort queryParallel.atoms]
    rw [hsum, hA]; simp

/-- The general theorem `Query.exists_fractionalVertexCoverNumber` applies without admissibility,
fullness or self-join-freeness: an empty-body query attains `τ = 0`. -/
example :
    ∃ τ : ℝ, IsLeast (⟨[], []⟩ : Query).fractionalVertexCoverValues τ ∧
      IsGreatest (⟨[], []⟩ : Query).fractionalEdgePackingValues τ ∧ τ = 0 := by
  obtain ⟨τ, hmin, hmax⟩ := (⟨[], []⟩ : Query).exists_fractionalVertexCoverNumber (by decide)
  refine ⟨τ, hmin, hmax, ?_⟩
  refine eq_of_cover_and_packing ⟨hmin, hmax⟩ (fun _ => 0) ?_ ?_ (fun _ => 0) ?_ ?_
  · refine ⟨fun _ _ => le_rfl, fun a => ?_⟩
    have ha := a.property
    simp [Query.atoms] at ha
  · simp [Query.hypergraphVertices, Query.varOrder, Query.headVars, Query.bodyVars]
  · refine ⟨fun _ => le_rfl, fun x hx => ?_⟩
    simp [Query.hypergraphVertices, Query.varOrder, Query.headVars, Query.bodyVars] at hx
  · have hsum : (∑ _a : (⟨[], []⟩ : Query).atoms, (0 : ℝ)) =
        ∑ _a ∈ (⟨[], []⟩ : Query).atoms, (0 : ℝ) := by
      rw [← Finset.sum_coe_sort (⟨[], []⟩ : Query).atoms]
    rw [hsum]
    simp [Query.atoms]

/-- `Query.exists_fractionalVertexCoverNumber` also handles non-full queries with self-joins:
`Q(x) = S₁(x, y), S₁(y, z)` attains `τ = 1`. -/
private def querySelfJoinNonFull : Query :=
  ⟨[.var 0], [(1, [.var 0, .var 1]), (1, [.var 1, .var 2])]⟩

example :
    ∃ τ : ℝ, IsLeast querySelfJoinNonFull.fractionalVertexCoverValues τ ∧
      IsGreatest querySelfJoinNonFull.fractionalEdgePackingValues τ ∧ τ = 1 := by
  obtain ⟨τ, hmin, hmax⟩ := querySelfJoinNonFull.exists_fractionalVertexCoverNumber (by decide)
  refine ⟨τ, hmin, hmax, ?_⟩
  let v : ℕ → ℝ := fun x => if x = 1 then 1 else 0
  let u : querySelfJoinNonFull.atoms → ℝ := fun a =>
    if a.val = (1, [.var 0, .var 1]) then 1 else 0
  have hV : querySelfJoinNonFull.hypergraphVertices = {0, 1, 2} := by decide
  have hA : querySelfJoinNonFull.atoms =
      {(1, [.var 0, .var 1]), (1, [.var 1, .var 2])} := by decide
  refine eq_of_cover_and_packing ⟨hmin, hmax⟩ v ?_ ?_ u ?_ ?_
  · refine ⟨fun _ _ => by dsimp [v]; split_ifs <;> norm_num, fun a => ?_⟩
    have ha : a.val ∈ ({(1, [.var 0, .var 1]), (1, [.var 1, .var 2])} : Finset _) :=
      hA ▸ a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · have he : querySelfJoinNonFull.hypergraphEdges a = {0, 1} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
    · have he : querySelfJoinNonFull.hypergraphEdges a = {1, 2} := by
        simp [Query.hypergraphEdges, ha, Term.vars]
      rw [he]; simp [v]
  · rw [hV]; simp [v]
  · refine ⟨fun _ => by dsimp [u]; split_ifs <;> norm_num, fun x hx => ?_⟩
    rw [hV] at hx
    have hsum : (∑ a : querySelfJoinNonFull.atoms,
        if x ∈ querySelfJoinNonFull.hypergraphEdges a then u a else 0) =
        ∑ a ∈ querySelfJoinNonFull.atoms, if x ∈ (a.2.flatMap Term.vars).toFinset then
          (if a = (1, [.var 0, .var 1]) then (1 : ℝ) else 0) else 0 := by
      rw [← Finset.sum_coe_sort querySelfJoinNonFull.atoms]
      rfl
    rw [hsum, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Term.vars]
  · have hsum : (∑ a : querySelfJoinNonFull.atoms, u a) =
        ∑ a ∈ querySelfJoinNonFull.atoms,
          (if a = (1, [.var 0, .var 1]) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort querySelfJoinNonFull.atoms]
    rw [hsum, hA]; simp

/-- Necessity of `hatomVars`: a query with a constant-only atom `S₁(5)` has no fractional vertex
cover and arbitrarily large fractional edge packings. -/
private def queryConstOnlyAtom : Query :=
  ⟨[], [(1, [.const 5])]⟩

example : queryConstOnlyAtom.fractionalVertexCoverValues = ∅ := by
  ext t
  simp only [Query.fractionalVertexCoverValues, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro v hv _
  let a : queryConstOnlyAtom.atoms := ⟨(1, [.const 5]), by decide⟩
  have hcov := hv.2 a
  have he : queryConstOnlyAtom.hypergraphEdges a = ∅ := by decide
  rw [he, Finset.sum_empty] at hcov
  norm_num at hcov

example : ∀ M : ℝ, ∃ t ∈ queryConstOnlyAtom.fractionalEdgePackingValues, M < t := by
  intro M
  let w : ℝ := max 0 (M + 1)
  have hw0 : 0 ≤ w := le_max_left 0 (M + 1)
  have hwM : M < w := lt_of_lt_of_le (by linarith) (le_max_right 0 (M + 1))
  let u : queryConstOnlyAtom.atoms → ℝ := fun _ => w
  have hA : queryConstOnlyAtom.atoms = {(1, [.const 5])} := by decide
  have hu : queryConstOnlyAtom.IsFractionalEdgePacking u := by
    refine ⟨fun _ => hw0, fun x hx => ?_⟩
    simp [queryConstOnlyAtom, Query.hypergraphVertices, Query.varOrder, Query.headVars,
      Query.bodyVars, Term.vars] at hx
  have hsum : ∑ a : queryConstOnlyAtom.atoms, u a = w := by
    have h1 : (∑ a : queryConstOnlyAtom.atoms, u a) = ∑ _a ∈ queryConstOnlyAtom.atoms, w := by
      rw [← Finset.sum_coe_sort queryConstOnlyAtom.atoms]
    rw [h1, hA]
    simp
  exact ⟨w, ⟨u, hu, hsum.symm⟩, hwM⟩

end CSLibExtTest.Databases.QueryHypergraph
