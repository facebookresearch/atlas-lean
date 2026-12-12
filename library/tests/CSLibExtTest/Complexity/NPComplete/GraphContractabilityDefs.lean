/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphContractabilityDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphContractabilityInstance) :
    graphContractabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphContractabilityFeasible i := by
  simp [graphContractabilityDec, bitDecode_bitEncode]

/-- A set with a vertex adjacent to all its other vertices induces a connected graph. -/
private theorem connected_of_center {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (c : Fin n)
    (hc : c ∈ S) (h : ∀ x ∈ S, x ≠ c → G.Adj c x) : (G.induce S).Connected := by
  have : Nonempty S := ⟨⟨c, hc⟩⟩
  have hr : ∀ x : S, (G.induce S).Reachable ⟨c, hc⟩ x := fun ⟨x, hx⟩ => by
    by_cases hxc : x = c
    · subst hxc; rfl
    · exact SimpleGraph.Adj.reachable (by simpa using h x hx hxc)
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

/-- The path `0 - 1 - 2` contracted onto the edge `0 - 1`. -/
private abbrev contr : GraphContractabilityInstance := (3, [(0, 1), (1, 2)], 2, [(0, 1)])

/-- Contracting the edge `0 - 1` of the path: the fibres `{0, 1}` and `{2}` are connected, and the
remaining edge `1 - 2` becomes the edge `0 - 1`. -/
private theorem contr_feasible : GraphContractabilityFeasible contr := by
  refine ⟨fun v => if (v : ℕ) < 2 then 0 else 1, fun x => ?_, ?_⟩
  · fin_cases x
    · refine connected_of_center _ _ 0 (by simp) fun y hy hy0 => ?_
      simp only [Set.mem_ofPred_eq] at hy
      simp only [GraphG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases y <;> simp_all
    · refine connected_of_center _ _ 2 (by simp) fun y hy hy2 => ?_
      simp only [Set.mem_ofPred_eq] at hy
      fin_cases y <;> simp_all
  · ext a b
    simp only [SimpleGraph.map_adj', GraphG, GraphH, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- The path contracts onto the edge: accepted. -/
example : graphContractabilityDec (bitEncode contr) = true := by
  have hw : WellFormed contr := by unfold WellFormed; decide
  simp [graphContractabilityDec, bitDecode_bitEncode, hw, contr_feasible]

/-- In a graph without edges, two distinct vertices are not reachable from each other. -/
private theorem not_reachable_of_no_adj {V : Type*} {G : SimpleGraph V} (h : ∀ u v, ¬ G.Adj u v)
    {a b : V} (hab : a ≠ b) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | cons hadj _ => exact h _ _ hadj

/-- Fibres must be connected: two isolated vertices contract onto one vertex only through the
fibre `{0, 1}`, which is disconnected. The image would be right, so the instance is well formed
but rejected. -/
example : WellFormed ((2, [], 1, []) : GraphContractabilityInstance) ∧
    graphContractabilityDec (bitEncode ((2, [], 1,
        []) : GraphContractabilityInstance)) = false := by
  have h : ¬ GraphContractabilityFeasible ((2, [], 1, []) : GraphContractabilityInstance) := by
    rintro ⟨f, hcon, -⟩
    have h0 : (0 : Fin 2) ∈ {v | f v = f 0} := rfl
    have h1 : (1 : Fin 2) ∈ {v | f v = f 0} := Subsingleton.elim _ _
    refine not_reachable_of_no_adj (fun x y hxy => ?_) (a := ⟨0, h0⟩) (b := ⟨1, h1⟩)
      (fun e => absurd (congrArg Subtype.val e) (show (0 : Fin 2) ≠ 1 by decide))
      ((hcon (f 0)).preconnected _ _)
    simp [GraphG, Cslib.Complexity.Karp.edgeGraph] at hxy
  exact ⟨by unfold WellFormed; decide, by simp [graphContractabilityDec, bitDecode_bitEncode, h]⟩

/-- Every vertex of `H` needs a nonempty fibre: one vertex cannot contract onto two. -/
example : ¬ GraphContractabilityFeasible ((1, [], 2, []) : GraphContractabilityInstance) := by
  rintro ⟨f, hcon, -⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, f 0 ≠ b := ⟨f 0 + 1, by
    generalize f 0 = a
    revert a
    decide⟩
  obtain ⟨⟨v, hv⟩⟩ := (hcon b).nonempty
  rw [Subsingleton.elim v 0] at hv
  exact hb hv

/-- The image must be all of `H`: contracting nothing, the edge stays an edge, so it does not
give two isolated vertices. -/
example : ¬ GraphContractabilityFeasible ((2, [(0, 1)], 2, []) : GraphContractabilityInstance) := by
  rintro ⟨f, hcon, hmap⟩
  have hb : ∀ b, ∃ v, f v = b := fun b => by
    obtain ⟨⟨v, hv⟩⟩ := (hcon b).nonempty
    exact ⟨v, hv⟩
  have hne : f 0 ≠ f 1 := by
    intro e
    obtain ⟨b, hb'⟩ : ∃ b : Fin 2, f 0 ≠ b := ⟨f 0 + 1, by
      generalize f 0 = a
      revert a
      decide⟩
    obtain ⟨v, hv⟩ := hb b
    rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
    · exact hb' hv
    · exact hb' (e.trans hv)
  have hadj : ((GraphG ((2, [(0, 1)], 2,
      []) : GraphContractabilityInstance)).map f).Adj (f 0) (f 1) :=
    ⟨hne, 0, 1, by simp [GraphG, Cslib.Complexity.Karp.edgeGraph], rfl, rfl⟩
  rw [hmap] at hadj
  simp [GraphH, Cslib.Complexity.Karp.edgeGraph] at hadj

/-- An edge of `H` listed in both directions is malformed. -/
example :
    ¬ WellFormed ((3, [(0, 1), (1, 2)], 2, [(0, 1), (1, 0)]) : GraphContractabilityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphContractabilityDec [true] = false := by
  have h : bitDecode (α := GraphContractabilityInstance) [true] = none := rfl
  simp [graphContractabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
