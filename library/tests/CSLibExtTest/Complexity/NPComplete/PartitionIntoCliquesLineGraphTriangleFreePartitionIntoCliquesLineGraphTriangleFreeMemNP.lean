/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreePartitionIntoCliquesLineGraphTriangleFreeMemNP
import Mathlib.Tactic.FinCases

/-!
# PARTITION INTO CLIQUES on line graphs of triangle-free graphs: NP membership tests

The tests accept an edge (the line graph of a path with two edges) covered by one clique, reject a
claw (feasible, but not a line graph), malformed edge lists and bounds, an infeasible instance and
an undecodable bit string, and extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreePartitionIntoCliquesLineGraphTriangleFreeMemNP

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesInstance Graph
  WellFormed PartitionIntoCliquesFeasible)

private abbrev adjacentPair : PartitionIntoCliquesInstance := (2, [(0, 1)], 1)

private abbrev rootPath : SimpleGraph (Fin 3) :=
  Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]

private lemma root_edges (e : rootPath.edgeSet) :
    (e : Sym2 (Fin 3)) = s(0, 1) ∨ (e : Sym2 (Fin 3)) = s(1, 2) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at he
    fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]

private def adjacentPairIso : Graph adjacentPair ≃g rootPath.lineGraph where
  toFun v := if v = 0 then ⟨s(0, 1), by simp [Cslib.Complexity.Karp.edgeGraph]⟩
    else ⟨s(1, 2), by simp [Cslib.Complexity.Karp.edgeGraph]⟩
  invFun e := if (e : Sym2 (Fin 3)) = s(0, 1) then 0 else 1
  left_inv v := by fin_cases v <;> decide
  right_inv e := by
    rcases root_edges e with h | h
    · simp only [h, ↓reduceIte]
      exact Subtype.ext h.symm
    · have hn : (e : Sym2 (Fin 3)) ≠ s(0, 1) := by rw [h]; decide
      simp only [hn, ↓reduceIte]
      exact Subtype.ext h.symm
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, SimpleGraph.lineGraph_adj_iff_exists, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> simp [Sym2.mem_iff]

private lemma adjacentPair_accepts :
    partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode adjacentPair) = true := by
  have hroot : rootPath.Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩)
      (by
        intro u v huv hcol
        have he := congrArg (Fin.val (n := 2)) hcol
        simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all)⟩
  have hw : LineGraphWellFormed adjacentPair :=
    ⟨by unfold WellFormed; decide, 3, rootPath, hroot.cliqueFree (by decide),
      ⟨adjacentPairIso⟩⟩
  have hf : PartitionIntoCliquesFeasible adjacentPair := by
    refine ⟨1, le_rfl, fun _ => 0, fun _ u _ v _ huv => ?_⟩
    change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)])
    fin_cases u <;> fin_cases v <;> simp_all
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, hw, hf]

/-- An edge is a line graph of a triangle-free path and needs only one clique. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode adjacentPair) = true :=
  adjacentPair_accepts

/-- NP membership supplies one verifier for both accepting and rejecting inputs. -/
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode adjacentPair).length ∧
      R (bitEncode adjacentPair, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hpoly, hspec⟩ := partitionIntoCliquesLineGraphTriangleFree_mem_NP
  refine ⟨p, R, hpoly, hspec _ |>.mp adjacentPair_accepts, ?_⟩
  intro w hw
  rw [Bool.eq_false_iff]
  intro hr
  have hx := (hspec [true]).mpr ⟨w, hw, hr⟩
  have hd : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, hd] at hx

/-- An undecodable input cannot pass any bounded NP certificate. -/
example (x : List Bool) (hd : bitDecode (α := PartitionIntoCliquesInstance) x = none) :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      Cslib.Complexity.IsPolyTime R ∧
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hpoly, hspec⟩ := partitionIntoCliquesLineGraphTriangleFree_mem_NP
  refine ⟨p, R, hpoly, ?_⟩
  intro w hw
  rw [Bool.eq_false_iff]
  intro hr
  have hx := (hspec x).mpr ⟨w, hw, hr⟩
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, hd] at hx

private lemma rejects_malformed (i : PartitionIntoCliquesInstance) (hw : ¬ WellFormed i) :
    partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode i) = false := by
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, LineGraphWellFormed, hw]

private abbrev claw : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

private lemma claw_adj (u v : Fin 4) :
    (Graph claw).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (0, 2), (0, 3)] ∨
    (v.val, u.val) ∈ [(0, 1), (0, 2), (0, 3)])) ↔ _
  fin_cases u <;> fin_cases v <;> decide

private lemma claw_not_root : ¬ IsLineGraphOfTriangleFree (Graph claw) := by
  rintro ⟨k, H, -, ⟨iso⟩⟩
  have meet (i : Fin 4) (hi : i ≠ 0) :
      ∃ v : Fin k, v ∈ (iso 0 : Sym2 (Fin k)) ∧ v ∈ (iso i : Sym2 (Fin k)) :=
    (SimpleGraph.lineGraph_adj_iff_exists.mp
      (iso.map_adj_iff.mpr ((claw_adj 0 i).mpr ⟨hi.symm, Or.inl rfl⟩))).2
  have apart (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
      (v : Fin k) (hvi : v ∈ (iso i : Sym2 (Fin k)))
      (hvj : v ∈ (iso j : Sym2 (Fin k))) : False := by
    have ha := iso.map_adj_iff.mp (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨iso.injective.ne hij, v, hvi, hvj⟩)
    exact ((claw_adj i j).mp ha).2.elim hi hj
  obtain ⟨a, ha, ha₁⟩ := meet 1 (by decide)
  obtain ⟨b, hb, hb₂⟩ := meet 2 (by decide)
  obtain ⟨c, hc, hc₃⟩ := meet 3 (by decide)
  by_cases hab : a = b
  · subst b
    exact apart 1 2 (by decide) (by decide) (by decide) a ha₁ hb₂
  have he : (iso 0 : Sym2 (Fin k)) = s(a, b) :=
    (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
  rw [he, Sym2.mem_iff] at hc
  rcases hc with rfl | rfl
  · exact apart 1 3 (by decide) (by decide) (by decide) c ha₁ hc₃
  · exact apart 2 3 (by decide) (by decide) (by decide) c hb₂ hc₃

/-- A feasible, well-formed claw is rejected by the line-graph restriction. -/
example : WellFormed claw ∧ PartitionIntoCliquesFeasible claw ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode claw) = false := by
  classical
  have hf : PartitionIntoCliquesFeasible claw := by
    refine ⟨3, le_rfl,
      fun v => if v.val = 0 then 0 else ⟨v.val - 1, by have h : v.val < 4 := v.isLt; omega⟩,
      ?_⟩
    intro j u hu v hv huv
    rw [claw_adj]
    fin_cases u <;> fin_cases v <;> fin_cases j <;> simp_all
  refine ⟨by unfold WellFormed; decide, hf, ?_⟩
  rw [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode]
  exact decide_eq_false (fun h => claw_not_root h.1.2)

/-- Duplicate edges violate well-formedness. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- Both orientations of an edge violate well-formedness. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- Self-loops violate well-formedness. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 0)], 1) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- An out-of-range endpoint violates well-formedness. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 2)], 1) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- The clique budget must be positive. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 1)], 0) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- The clique budget cannot exceed the number of vertices. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

/-- One edge and an isolated vertex cannot form one clique. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((3, [(0, 1)], 1) : PartitionIntoCliquesInstance)) = false := by
  have hf : ¬ PartitionIntoCliquesFeasible ((3, [(0, 1)], 1) :
      PartitionIntoCliquesInstance) := by
    rintro ⟨k, hk, c, hc⟩
    change k ≤ 1 at hk
    have he : c 2 = c 0 := Fin.ext (by have := (c 2).isLt; have := (c 0).isLt; omega)
    have ha := hc (c 0) (show c 0 = c 0 from rfl) he (by decide : (0 : Fin 3) ≠ 2)
    change (0 : Fin 3) ≠ 2 ∧ ((0, 2) ∈ [(0, 1)] ∨ (2, 0) ∈ [(0, 1)]) at ha
    simp at ha
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, hf]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreePartitionIntoCliquesLineGraphTriangleFreeMemNP
