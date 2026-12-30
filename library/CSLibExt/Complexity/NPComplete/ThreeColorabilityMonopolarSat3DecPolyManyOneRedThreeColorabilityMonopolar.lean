/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# 3SAT reduces to 3-colorability of monopolar graphs

`sat3Dec_polyManyOneRed_threeColorabilityMonopolar` uses the GRAPH COLORING reduction.
Deleting the original vertices leaves one disjoint triangle per edge occurrence.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar

open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev ThreeColorabilityMonopolarInstance := ℕ × List (ℕ × ℕ)

/-- The GRAPH COLORING instance with the same graph and bound `K = 3`. -/
abbrev withThreeColors (i : ThreeColorabilityMonopolarInstance) : GraphColoringInstance :=
  (i.1, i.2, 3)

/-- `G` is monopolar: its vertex set splits into a stable set `A` and the rest `Aᶜ`, which induces a
union of vertex-disjoint cliques (a cluster graph). -/
def IsMonopolar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Set (Fin n), G.IsIndepSet A ∧ ClusterDeletion.IsClusterGraph (G.induce Aᶜ)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (GRAPH
COLORING's well-formedness), and the graph is monopolar. -/
def WellFormed (i : ThreeColorabilityMonopolarInstance) : Prop :=
  GraphColoring.WellFormed (withThreeColors i) ∧ IsMonopolar (Graph (withThreeColors i))

/-- The graph is properly 3-colorable. -/
def ThreeColorabilityMonopolarFeasible (i : ThreeColorabilityMonopolarInstance) : Prop :=
  GraphColoringFeasible (withThreeColors i)

open Classical in
/-- 3-COLORABILITY OF MONOPOLAR GRAPHS as a decision problem over bitstrings. -/
noncomputable def threeColorabilityMonopolarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ThreeColorabilityMonopolarInstance) x with
  | some i => decide (WellFormed i ∧ ThreeColorabilityMonopolarFeasible i)
  | none => false

section Helpers

open GraphColoring.Hardness GraphColoring.Transducer
open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem triangle {n x y u v c : ℕ} (hx : n ≤ x) (hy : n ≤ y)
    (hne : x ≠ y) (hu : u < n) (hv : v < n) :
    ((x, y) ∈ gadget u v c ∨ (y, x) ∈ gadget u v c) ↔
      c ≤ x ∧ x < c + 3 ∧ c ≤ y ∧ y < c + 3 := by
  simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    show x ≠ u by omega, show y ≠ u by omega, show x ≠ v by omega, show y ≠ v by omega,
    false_and, and_false, false_or]
  constructor
  · omega
  · intro h
    have ax : x = c ∨ x = c + 1 ∨ x = c + 2 := by omega
    have ay : y = c ∨ y = c + 1 ∨ y = c + 2 := by omega
    rcases ax with ax | ax | ax <;> rcases ay with ay | ay | ay <;> omega

-- Among fresh vertices, adjacency is determined by the index of the allocating edge.
private theorem fresh_edges {n x y : ℕ} (hx : n ≤ x) (hy : n ≤ y) (hne : x ≠ y)
    (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (c : ℕ) (hc : n ≤ c) (bx : x < c + 3 * es.length) (by' : y < c + 3 * es.length) :
    ((x, y) ∈ gad c es ∨ (y, x) ∈ gad c es) ↔
      c ≤ x ∧ c ≤ y ∧ (x - c) / 3 = (y - c) / 3 := by
  induction es generalizing c with
  | nil => simp [gad] at bx ⊢; omega
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := hb (u, v) (by simp)
    simp only [List.length_cons] at bx by'
    have ht := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)) (c + 3)
      (by omega) (by omega) (by omega)
    rw [gad, List.mem_append, List.mem_append, or_or_or_comm, ht,
      triangle hx hy hne hu hv]
    omega

private theorem cluster_of_labels {V : Type} (G : SimpleGraph V) (label : V → ℕ)
    (h : ∀ x y, x ≠ y → (G.Adj x y ↔ label x = label y)) :
    ClusterDeletion.IsClusterGraph G := by
  rintro x y hne ⟨w⟩
  apply (h x y hne).mpr
  clear hne
  induction w with
  | nil => rfl
  | cons a _ ih => exact ((h _ _ a.ne).mp a).trans ih

private theorem monopolar_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : IsMonopolar (Graph (target n es)) := by
  change IsMonopolar (edgeGraph (n + 3 * es.length) (gad n es))
  refine ⟨{x | x.val < n}, ?_, ?_⟩
  · intro x hx y hy _ hadj
    change x.val < n at hx
    change y.val < n at hy
    have hm := (gad_good n es n le_rfl hb).2
    rcases hadj.2 with h | h
    · have := (hm (x.val, y.val) h).1
      omega
    · have := (hm (y.val, x.val) h).1
      omega
  · apply cluster_of_labels _ (fun x => (x.val.val - n) / 3)
    intro x y hne
    have hx : n ≤ x.val.val := Nat.le_of_not_lt x.property
    have hy : n ≤ y.val.val := Nat.le_of_not_lt y.property
    have hd : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have he := fresh_edges hx hy (fun h => hd (Fin.ext h)) es hb n le_rfl
      x.val.isLt y.val.isLt
    change (x.val ≠ y.val ∧ ((x.val.val, y.val.val) ∈ gad n es ∨
      (y.val.val, x.val.val) ∈ gad n es)) ↔ _
    exact ⟨fun h => (he.mp h.2).2.2, fun h => ⟨hd, he.mpr ⟨hx, hy, h⟩⟩⟩

private def dropBound (s : List Bool) : List Bool :=
  delimit (firstFrame s) ++ firstFrame (afterFrame s)

private theorem polyDrop : IsPolyTime dropBound :=
  polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)

private theorem project_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    GraphColoring.graphColoringDec (bitEncode (target n es)) =
      threeColorabilityMonopolarDec (dropBound (bitEncode (target n es))) := by
  let i : ThreeColorabilityMonopolarInstance := (n + 3 * es.length, gad n es)
  have hp : dropBound (bitEncode (target n es)) = bitEncode i := by
    change dropBound (delimit (bitEncode i.1) ++
      (delimit (bitEncode i.2) ++ bitEncode (3 : ℕ))) = delimit (bitEncode i.1) ++ bitEncode i.2
    simp only [dropBound, firstFrame_delimit, afterFrame_delimit]
  rw [hp]
  apply Bool.eq_iff_iff.mpr
  simp only [GraphColoring.graphColoringDec, threeColorabilityMonopolarDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1, monopolar_target hb⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

end Helpers

open Cslib.Complexity.Karp GraphColoring.Hardness GraphColoring.Transducer in
/-- **3SAT reduces to 3-COLORABILITY OF MONOPOLAR GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Barbato and Bezzi (2021); Garey and Johnson (1979), [GT4]
(parent problem); ISGCI, class "monopolar". -/
public theorem sat3Dec_polyManyOneRed_threeColorabilityMonopolar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec threeColorabilityMonopolarDec
    := by
  obtain ⟨f, hf, hs⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP
  refine ⟨dropBound ∘ convF ∘ reduceCol ∘ f,
    ((hf.comp isPolyTime_reduceCol).comp isPolyTime_convF).comp polyDrop, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range (f x)
  simp only [hs x, satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, convF_encodeE]
  exact (graphColoringDec_target hb).symm.trans
    (project_target fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar
