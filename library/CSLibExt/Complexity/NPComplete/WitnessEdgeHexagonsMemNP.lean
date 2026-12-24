/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WitnessEdgeHexagonsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP

A certificate for an instance `(M, H, V)` is a list `P` of entries `(idx, r, c, b)`: the step
index `idx`, the grid vertex `(r, c)` visited at step `idx`, and a Boolean flag `b` recording
whether the step from `(r, c)` to the next vertex in `P` traverses a hexagon edge (`false` on the
last entry). The check `check i P` verifies that:

* the grid has at least two rows and two columns, the mark and hexagon tables have matching
  dimensions, every mark is at most `3`, and no interior vertex holds an end cap (`wfDims`,
  `wfShape`, `wfInterior`);
* `P` is nonempty and every entry lies inside the grid (`boundsOk`);
* `P` starts at index `0` on a start circle, ends on an end cap with flag `false`, increments the
  step index by `1` at every consecutive pair of entries, takes orthogonal steps in the grid,
  visits no vertex twice (entries with distinct indices have distinct coordinates), flags every
  step according to whether its grid edge carries a hexagon, and flags as many steps as there are
  `true` entries across `H` and `V` (`pathOk`).

Because `P` is a simple path, its edges are pairwise distinct, so flagging as many hexagon edges
along `P` as exist in `H` and `V` implies that every hexagon edge appears in `P`.

* `check_sound`, `check_complete`: a passing certificate yields a well-formed feasible instance,
  and a well-formed feasible instance passes the certificate extracted from a solution path, with
  at most `21 (|x| + 1)²` bits on any encoding `x` of the instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, evaluated on the raw input with the polynomial-time frame
  loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the finite-state scans of
  `Cslib.Complexity.PolynomialEncoding.StreamScan` (`polyVerify`); `checkRaw_eq` relates it to
  `check`. The frame-unframing and list-length helpers follow
  `CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`, and the frame-marking helper follows
  `CSLibExt.Complexity.NPComplete.MinTwoSatMemNP`.
* `witnessEdgeHexagons_mem_NP`: WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyAppend polyBlocks blocks_frame marks marks_frames unframeBits
    unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate entry `(idx, r, c, b)`: step index, row, column, and whether the edge to the
next entry carries a hexagon (`false` on the last entry). -/
private abbrev Entry := ℕ × ℕ × ℕ × Bool

/-- The certificate: the sequence of entries along the solution path. -/
private abbrev Certificate := List Entry

/-- Orthogonal adjacency on grid coordinates `(r₁, c₁)` and `(r₂, c₂)`. -/
private def gridAdj (r₁ c₁ r₂ c₂ : ℕ) : Bool :=
  (decide (r₁ = r₂) && (decide (c₁ + 1 = c₂) || decide (c₂ + 1 = c₁))) ||
    (decide (c₁ = c₂) && (decide (r₁ + 1 = r₂) || decide (r₂ + 1 = r₁)))

/-- Whether the grid edge between `(r₁, c₁)` and `(r₂, c₂)` carries a hexagon in `(H, V)`. -/
private def stepHasHex (H V : List (List Bool)) (r₁ c₁ r₂ c₂ : ℕ) : Bool :=
  (decide (r₁ = r₂) && decide (c₁ + 1 = c₂) && (H.getD r₁ []).getD c₁ false) ||
    (decide (r₁ = r₂) && decide (c₂ + 1 = c₁) && (H.getD r₂ []).getD c₂ false) ||
    (decide (c₁ = c₂) && decide (r₁ + 1 = r₂) && (V.getD r₁ []).getD c₁ false) ||
    (decide (c₁ = c₂) && decide (r₂ + 1 = r₁) && (V.getD r₂ []).getD c₂ false)

/-- Grid dimensions: at least two rows and at least two columns. -/
private def wfDims (i : WitnessEdgeHexagonsInstance) : Bool :=
  decide (1 < rows i) && decide (1 < cols i)

/-- Table shapes and vertex mark bounds (`≤ 3`). -/
private def wfShape (i : WitnessEdgeHexagonsInstance) : Bool :=
  i.1.all (fun row => decide (row.length = cols i) && row.all fun e => decide (e < 4)) &&
    decide (i.2.1.length = rows i) &&
    i.2.1.all (fun row => decide (row.length = cols i - 1)) &&
    decide (i.2.2.length = rows i - 1) &&
    i.2.2.all fun row => decide (row.length = cols i)

/-- No interior vertex carries an end cap (marks `2` or `3`). -/
private def wfInterior (i : WitnessEdgeHexagonsInstance) : Bool :=
  i.1.tail.dropLast.all fun row => row.tail.dropLast.all fun e => decide (e < 2)

/-- Nonemptiness and coordinate bounds of a certificate. -/
private def boundsOk (i : WitnessEdgeHexagonsInstance) (P : Certificate) : Bool :=
  !P.isEmpty && P.all fun e => decide (e.2.1 < rows i) && decide (e.2.2.1 < cols i)

/-- Mark `m` is a start circle (`1` or `3`). -/
private def isStartMark (m : ℕ) : Bool := decide (m = 1) || decide (m = 3)

/-- Mark `m` is an end cap (`2` or `3`). -/
private def isEndMark (m : ℕ) : Bool := decide (m = 2) || decide (m = 3)

/-- Consecutive-entry check: `e` followed by `e'`. -/
private def stepOk (H V : List (List Bool)) (e e' : Entry) : Bool :=
  decide (e.1 + 1 = e'.1) && gridAdj e.2.1 e.2.2.1 e'.2.1 e'.2.2.1 &&
    (e.2.2.2 == stepHasHex H V e.2.1 e.2.2.1 e'.2.1 e'.2.2.1)

/-- Last-entry check: an end cap with edge flag `false`. -/
private def lastOk (i : WitnessEdgeHexagonsInstance) (e : Entry) : Bool :=
  isEndMark (mark i e.2.1 e.2.2.1) && !e.2.2.2

/-- Path, distinctness and hexagon-count check on a nonempty in-bounds certificate. -/
private def pathOk (i : WitnessEdgeHexagonsInstance) (P : Certificate) : Bool :=
  let e₀ := P.headD (0, 0, 0, false)
  let eLast := P.getLastD (0, 0, 0, false)
  decide (e₀.1 = 0) && isStartMark (mark i e₀.2.1 e₀.2.2.1) &&
    ((P.zip P.tail).all (fun q => stepOk i.2.1 i.2.2 q.1 q.2) && lastOk i eLast) &&
    (P.all fun e => P.all fun e' =>
      decide (e.1 = e'.1) || !(decide (e.2.1 = e'.2.1) && decide (e.2.2.1 = e'.2.2.1))) &&
    decide ((P.map (·.2.2.2)).count true =
      i.2.1.flatten.count true + i.2.2.flatten.count true)

/-- The check of a certificate against a decoded instance. -/
private def check (i : WitnessEdgeHexagonsInstance) (P : Certificate) : Bool :=
  wfDims i && wfShape i && wfInterior i && boundsOk i P && pathOk i P

/-! ### Grid and hexagon counting helpers -/

/-- Orthogonal adjacency in `gridGraph i` matches `gridAdj` on coordinates. -/
private theorem gridGraph_adj_iff (i : WitnessEdgeHexagonsInstance) (u v : Vertex i) :
    (gridGraph i).Adj u v ↔ gridAdj u.1 u.2 v.1 v.2 = true := by
  simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, gridAdj,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  tauto

/-- `stepHasHex` is true on `(u, v)` exactly when `HasHexagon i u v ∨ HasHexagon i v u`. -/
private theorem stepHasHex_iff (i : WitnessEdgeHexagonsInstance) (u v : Vertex i) :
    stepHasHex i.2.1 i.2.2 u.1 u.2 v.1 v.2 = true ↔ HasHexagon i u v ∨ HasHexagon i v u := by
  simp only [stepHasHex, HasHexagon, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- Counting `true` entries of a rectangular `List (List Bool)` equals filtering `Fin R × Fin C`. -/
private theorem card_grid_true {A : List (List Bool)} {R C : ℕ}
    (hR : A.length = R) (hC : ∀ row ∈ A, row.length = C) :
    (Finset.univ.filter fun q : Fin R × Fin C =>
      (A.getD q.1 []).getD q.2 false = true).card = A.flatten.count true := by
  rw [Finset.card_filter, Fintype.sum_prod_type, List.count_flatten]
  have hrow : ∀ r : Fin R,
      (∑ c : Fin C, if (A.getD r.1 []).getD c.1 false = true then 1 else 0) =
        (A[r.1]'(hR.symm ▸ r.isLt)).count true := by
    intro r
    have hr : (r : ℕ) < A.length := hR.symm ▸ r.isLt
    have hlen : (A[r.1]'hr).length = C := hC _ (List.getElem_mem hr)
    rw [← Finset.card_filter]
    have hcnt : (A[r.1]'hr).count true =
        (Finset.univ.filter fun c : Fin (A[r.1]'hr).length => (A[r.1]'hr)[c.1] = true).card := by
      conv_lhs => rw [← List.ofFn_getElem (xs := A[r.1]'hr)]
      rw [List.count_ofFn]
    rw [hcnt]
    refine Finset.card_bij (fun c _ => ⟨c.1, hlen.symm ▸ c.isLt⟩) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hc' : c.1 < (A[r.1]'hr).length := hlen.symm ▸ c.isLt
      rwa [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc'] at hc
    · intro c₁ _ c₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨⟨c.1, hlen ▸ c.isLt⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ c.isLt]
  simp_rw [hrow]
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp [hR]) fun j hj₁ hj₂ => ?_
  simp

/-- The set of all grid edges carrying a hexagon in a well-formed-shape instance. -/
private def hexEdgeSet (i : WitnessEdgeHexagonsInstance) (hC : 1 < cols i) (hR : 1 < rows i) :
    Finset (Sym2 (Vertex i)) :=
  ((Finset.univ.filter fun q : Fin (rows i) × Fin (cols i - 1) =>
      (i.2.1.getD q.1 []).getD q.2 false = true).image fun q =>
    s((q.1, ⟨q.2, by omega⟩), (q.1, ⟨q.2 + 1, by omega⟩))) ∪
  ((Finset.univ.filter fun q : Fin (rows i - 1) × Fin (cols i) =>
      (i.2.2.getD q.1 []).getD q.2 false = true).image fun q =>
    s((⟨q.1, by omega⟩, q.2), (⟨q.1 + 1, by omega⟩, q.2)))

/-- Membership in `hexEdgeSet` characterizes grid edges with a hexagon. -/
private theorem mem_hexEdgeSet_iff {i : WitnessEdgeHexagonsInstance}
    (hC : 1 < cols i) (hR : 1 < rows i) (e : Sym2 (Vertex i)) :
    e ∈ hexEdgeSet i hC hR ↔ ∃ u v : Vertex i, HasHexagon i u v ∧ s(u, v) = e := by
  simp only [hexEdgeSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, HasHexagon]
  constructor
  · rintro (⟨⟨r, c⟩, hh, rfl⟩ | ⟨⟨r, c⟩, hv, rfl⟩)
    · exact ⟨(r, ⟨c.1, by omega⟩), (r, ⟨c.1 + 1, by omega⟩), Or.inl ⟨rfl, rfl, hh⟩, rfl⟩
    · exact ⟨(⟨r.1, by omega⟩, c), (⟨r.1 + 1, by omega⟩, c), Or.inr ⟨rfl, rfl, hv⟩, rfl⟩
  · rintro ⟨u, v, (⟨hr, hc, hh⟩ | ⟨hc, hr, hv⟩), rfl⟩
    · left
      refine ⟨(u.1, ⟨u.2.1, by omega⟩), hh, ?_⟩
      rw [Sym2.eq_iff]
      left
      exact ⟨Prod.ext rfl (Fin.ext rfl), Prod.ext (Fin.ext hr) (Fin.ext hc)⟩
    · right
      refine ⟨(⟨u.1.1, by omega⟩, u.2), hv, ?_⟩
      rw [Sym2.eq_iff]
      left
      exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext hr) (Fin.ext hc)⟩

/-- The cardinality of `hexEdgeSet` equals the total number of `true` flags in `H` and `V`. -/
private theorem card_hexEdgeSet {i : WitnessEdgeHexagonsInstance}
    (hC : 1 < cols i) (hR : 1 < rows i)
    (hHlen : i.2.1.length = rows i) (hHrow : ∀ row ∈ i.2.1, row.length = cols i - 1)
    (hVlen : i.2.2.length = rows i - 1) (hVrow : ∀ row ∈ i.2.2, row.length = cols i) :
    (hexEdgeSet i hC hR).card = i.2.1.flatten.count true + i.2.2.flatten.count true := by
  unfold hexEdgeSet
  have hdisj : Disjoint
      ((Finset.univ.filter fun q : Fin (rows i) × Fin (cols i - 1) =>
        (i.2.1.getD q.1 []).getD q.2 false = true).image fun q =>
        s((q.1, ⟨q.2, by omega⟩), (q.1, ⟨q.2 + 1, by omega⟩)))
      ((Finset.univ.filter fun q : Fin (rows i - 1) × Fin (cols i) =>
        (i.2.2.getD q.1 []).getD q.2 false = true).image fun q =>
        s((⟨q.1, by omega⟩, q.2), (⟨q.1 + 1, by omega⟩, q.2))) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    obtain ⟨⟨r₁, c₁⟩, -, rfl⟩ := he₁
    obtain ⟨⟨r₂, c₂⟩, -, h⟩ := he₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₁
      have := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₂
      dsimp at *
      omega
    · have := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₁
      have := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₂
      dsimp at *
      omega
  have hinjH : Function.Injective (fun q : Fin (rows i) × Fin (cols i - 1) =>
      s((q.1, (⟨q.2, by omega⟩ : Fin (cols i))), (q.1, (⟨q.2 + 1, by omega⟩ : Fin (cols i))))) := by
    intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hr := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₁
      have hc := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₁
      exact Prod.ext (Fin.ext hr) (Fin.ext hc)
    · have hc₁ := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₁
      have hc₂ := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₂
      dsimp at hc₁ hc₂
      omega
  have hinjV : Function.Injective (fun q : Fin (rows i - 1) × Fin (cols i) =>
      s(((⟨q.1, by omega⟩ : Fin (rows i)), q.2), ((⟨q.1 + 1, by omega⟩ : Fin (rows i)), q.2))) := by
    intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hr := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₁
      have hc := congrArg (fun p : Vertex i => (p.2 : ℕ)) h₁
      exact Prod.ext (Fin.ext hr) (Fin.ext hc)
    · have hr₁ := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₁
      have hr₂ := congrArg (fun p : Vertex i => (p.1 : ℕ)) h₂
      dsimp at hr₁ hr₂
      omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjH,
    Finset.card_image_of_injective _ hinjV, card_grid_true hHlen hHrow, card_grid_true hVlen hVrow]

/-- The `j`-th edge of a walk joins the `j`-th and `(j + 1)`-th vertices of its support. -/
private theorem getElem_walk_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {j : ℕ} (hj : j < p.edges.length) :
    p.edges[j] =
      s(p.support[j]'(by
          rw [SimpleGraph.Walk.length_support]
          rw [SimpleGraph.Walk.length_edges] at hj; omega),
        p.support[j + 1]'(by
          rw [SimpleGraph.Walk.length_support]
          rw [SimpleGraph.Walk.length_edges] at hj; omega)) := by
  simp [SimpleGraph.Walk.edges_eq_zipWith_support]

private theorem card_filter_flag_eq_count {P : Certificate} (hPpos : 0 < P.length)
    (hlast : (P[P.length - 1]'(by omega)).2.2.2 = false) :
    (Finset.univ.filter fun j : Fin (P.length - 1) => (P[j.1]'(by omega)).2.2.2 = true).card =
      (P.map (·.2.2.2)).count true := by
  have hcnt' : (P.map (·.2.2.2)).count true =
      (Finset.univ.filter fun j : Fin P.length => (P[j.1]).2.2.2 = true).card := by
    conv_lhs => rw [← List.ofFn_getElem (xs := P.map (·.2.2.2))]
    rw [List.count_ofFn]
    refine Finset.card_bij (fun j _ => ⟨j.1, by simpa using j.isLt⟩)
      (fun j hj => by simpa using hj) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, by simp [j.isLt]⟩, by simpa using hj, by simp⟩)
  rw [hcnt']
  refine Finset.card_bij (fun j _ => ⟨j.1, by omega⟩)
    (fun j hj => by simpa using hj)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hjne : j.1 ≠ P.length - 1 := by
    intro heq
    have : (P[j.1]).2.2.2 = false := by simpa [heq] using hlast
    rw [this] at hj; contradiction
  refine ⟨⟨j.1, by omega⟩, by simpa using hj, by simp⟩

/-! ### Soundness and completeness of the decoded check -/

/-- **Soundness.** A passing certificate witnesses that the instance is well formed and feasible. -/
private theorem check_sound {i : WitnessEdgeHexagonsInstance} {P : Certificate}
    (h : check i P = true) : WellFormed i ∧ WitnessEdgeHexagonsFeasible i := by
  simp only [check, wfDims, wfShape, wfInterior, boundsOk, pathOk, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hR, hC⟩, ⟨⟨⟨⟨hMrow, hHlen⟩, hHrow⟩, hVlen⟩, hVrow⟩⟩, hint⟩, ⟨hPne, hbounds⟩⟩,
    ⟨⟨⟨⟨hidx0, hstart⟩, ⟨hsteps, hlast⟩⟩, hdist⟩, hcnt⟩⟩ := h
  have hPpos : 0 < P.length := List.length_pos_iff.mpr hPne
  have hMrow' : ∀ row ∈ i.1, row.length = cols i ∧ ∀ e ∈ row, e ≤ 3 :=
    fun row hrow => ⟨(hMrow row hrow).1, fun e he => Nat.lt_succ_iff.mp ((hMrow row hrow).2 e he)⟩
  have hboundEnd : ∀ v : Vertex i, IsEnd i v →
      (v.1 : ℕ) = 0 ∨ (v.1 : ℕ) + 1 = rows i ∨ (v.2 : ℕ) = 0 ∨ (v.2 : ℕ) + 1 = cols i := by
    intro v hv
    by_contra hnb
    push Not at hnb
    obtain ⟨hr0, hr1, hc0, hc1⟩ := hnb
    have hrlt : v.1.1 < i.1.length := v.1.isLt
    have hrowmem : i.1[v.1.1]'hrlt ∈ i.1.tail.dropLast := by
      have hlen : (i.1.tail.dropLast).length = rows i - 2 := by
        simp [rows]; omega
      have hidx : v.1.1 - 1 < (i.1.tail.dropLast).length := by omega
      have heq : (i.1.tail.dropLast)[v.1.1 - 1]'hidx = i.1[v.1.1]'hrlt := by
        rw [List.getElem_dropLast, List.getElem_tail]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hidx
    have hrowlen : (i.1[v.1.1]'hrlt).length = cols i := (hMrow' _ (List.getElem_mem hrlt)).1
    have hclt : v.2.1 < (i.1[v.1.1]'hrlt).length := hrowlen.symm ▸ v.2.isLt
    have hem : (i.1[v.1.1]'hrlt)[v.2.1]'hclt ∈ (i.1[v.1.1]'hrlt).tail.dropLast := by
      have hlen : ((i.1[v.1.1]'hrlt).tail.dropLast).length = cols i - 2 := by
        simp [hrowlen]; omega
      have hidx : v.2.1 - 1 < ((i.1[v.1.1]'hrlt).tail.dropLast).length := by omega
      have heq : ((i.1[v.1.1]'hrlt).tail.dropLast)[v.2.1 - 1]'hidx =
          (i.1[v.1.1]'hrlt)[v.2.1]'hclt := by
        rw [List.getElem_dropLast, List.getElem_tail]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hidx
    have hlt2 : (i.1[v.1.1]'hrlt)[v.2.1]'hclt < 2 := hint _ hrowmem _ hem
    have hm : mark i v.1 v.2 = (i.1[v.1.1]'hrlt)[v.2.1]'hclt := by
      rw [mark, List.getD_eq_getElem _ _ hrlt, List.getD_eq_getElem _ _ hclt]
    rcases hv with h2 | h3 <;> omega
  have hstep_at : ∀ j (hj : j + 1 < P.length),
      stepOk i.2.1 i.2.2 (P[j]'(by omega)) (P[j + 1]'hj) = true := by
    intro j hj
    have hz : j < (P.zip P.tail).length := by simp; omega
    have hmem := List.getElem_mem hz
    rw [List.getElem_zip, List.getElem_tail] at hmem
    exact hsteps _ hmem
  have hidx_eq : ∀ j (hj : j < P.length), (P[j]'hj).1 = j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have : P.headD (0, 0, 0, false) = P[0]'hj := by
        cases P with | nil => contradiction | cons _ _ => rfl
      rw [← this]
      exact hidx0
    | succ j ih =>
      intro hj
      have hst := hstep_at j hj
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hst
      rw [← hst.1.1, ih (by omega)]
  let vs : List (Vertex i) :=
    P.attach.map fun ⟨e, he⟩ => (⟨e.2.1, (hbounds e he).1⟩, ⟨e.2.2.1, (hbounds e he).2⟩)
  have hvs_len : vs.length = P.length := by simp [vs]
  have hvs_pos : 0 < vs.length := by omega
  have hvs_ne : vs ≠ [] := by simp [vs, hPne]
  have hvs_get : ∀ j (hj : j < vs.length),
      vs[j]'hj = (⟨(P[j]'(hvs_len ▸ hj)).2.1, (hbounds _ (List.getElem_mem (hvs_len ▸ hj))).1⟩,
        ⟨(P[j]'(hvs_len ▸ hj)).2.2.1, (hbounds _ (List.getElem_mem (hvs_len ▸ hj))).2⟩) := by
    intro j hj
    simp [vs]
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have h₁ := hvs_get a.1 a.isLt
    have h₂ := hvs_get b.1 b.isLt
    rw [h₁, h₂] at hab
    have haLt : a.1 < P.length := hvs_len ▸ a.isLt
    have hbLt : b.1 < P.length := hvs_len ▸ b.isLt
    have hr : (P[a.1]'haLt).2.1 = (P[b.1]'hbLt).2.1 :=
      congrArg (fun p : Vertex i => (p.1 : ℕ)) hab
    have hc : (P[a.1]'haLt).2.2.1 = (P[b.1]'hbLt).2.2.1 :=
      congrArg (fun p : Vertex i => (p.2 : ℕ)) hab
    have hd := hdist _ (List.getElem_mem haLt) _ (List.getElem_mem hbLt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at hd
    rcases hd with heq | hne
    · have ha := hidx_eq a.1 haLt
      have hb := hidx_eq b.1 hbLt
      exact Fin.ext (by omega)
    · rcases hne with hne | hne
      · exact (hne hr).elim
      · exact (hne hc).elim
  have hvs_chain : vs.IsChain (gridGraph i).Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    rw [hvs_get j (by omega), hvs_get (j + 1) hj, gridGraph_adj_iff]
    have hst := hstep_at j (hvs_len ▸ hj)
    simp only [stepOk, Bool.and_eq_true] at hst
    exact hst.1.2
  let p : (gridGraph i).Walk (vs.head hvs_ne) (vs.getLast hvs_ne) :=
    SimpleGraph.Walk.ofSupport vs hvs_ne hvs_chain
  have hp_sup : p.support = vs := SimpleGraph.Walk.support_ofSupport hvs_ne hvs_chain
  have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hp_sup]; exact hvs_nodup)
  have hstart' : IsStart i (vs.head hvs_ne) := by
    have hhd : vs.head hvs_ne = vs[0]'hvs_pos := List.head_eq_getElem_zero hvs_ne
    have h0 : P.headD (0, 0, 0, false) = P[0]'hPpos := by
      cases P with | nil => contradiction | cons _ _ => rfl
    rw [hhd, hvs_get 0 hvs_pos]
    rw [h0] at hstart
    simp only [isStartMark, Bool.or_eq_true, decide_eq_true_eq] at hstart
    exact hstart
  have hlast_eq : P.getLastD (0, 0, 0, false) = P[P.length - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hend' : IsEnd i (vs.getLast hvs_ne) := by
    have hgl : vs.getLast hvs_ne = vs[vs.length - 1]'(by omega) := List.getLast_eq_getElem hvs_ne
    rw [hgl, hvs_get (vs.length - 1) (by omega)]
    rw [hlast_eq] at hlast
    simp only [lastOk, isEndMark, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hlast
    unfold IsEnd
    simpa [hvs_len] using hlast.1
  have hlast_false : (P[P.length - 1]'(by omega)).2.2.2 = false := by
    rw [hlast_eq] at hlast
    simp only [lastOk, Bool.and_eq_true, Bool.not_eq_true'] at hlast
    exact hlast.2
  -- Show that every hexagon edge appears in `p.edges` by counting.
  have hp_elen : p.edges.length = P.length - 1 := by
    rw [SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_ofSupport, hvs_len]
  set J : Finset (Fin (P.length - 1)) :=
    Finset.univ.filter fun j => (P[j.1]'(by omega)).2.2.2 = true with hJ
  have hJcard : J.card = (P.map (·.2.2.2)).count true :=
    card_filter_flag_eq_count hPpos hlast_false
  let E : Finset (Sym2 (Vertex i)) := J.image fun j => p.edges[j.1]'(hp_elen.symm ▸ j.isLt)
  have hEcard : E.card = J.card := by
    refine Finset.card_image_of_injOn fun a _ b _ hab => ?_
    have hnodup := hp_path.isTrail.edges_nodup
    rw [List.nodup_iff_injective_getElem] at hnodup
    have hfin := @hnodup ⟨a.1, hp_elen.symm ▸ a.isLt⟩ ⟨b.1, hp_elen.symm ▸ b.isLt⟩ hab
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hEsub : E ⊆ hexEdgeSet i hC hR := by
    intro e he
    simp only [E, Finset.mem_image, hJ, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj, rfl⟩ := he
    rw [getElem_walk_edges p (hp_elen.symm ▸ j.isLt), mem_hexEdgeSet_iff]
    have hst := hstep_at j.1 (by omega)
    simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at hst
    have hsh : stepHasHex i.2.1 i.2.2 (P[j.1]'(by omega)).2.1 (P[j.1]'(by omega)).2.2.1
        (P[j.1 + 1]'(by omega)).2.1 (P[j.1 + 1]'(by omega)).2.2.1 = true := by
      rw [← hst.2, hj]
    have hsu : p.support[j.1]'(by rw [hp_sup, hvs_len]; omega) = vs[j.1]'(by omega) := by
      simp [hp_sup]
    have hsv : p.support[j.1 + 1]'(by rw [hp_sup, hvs_len]; omega) = vs[j.1 + 1]'(by omega) := by
      simp [hp_sup]
    have hvr₁ : ((vs[j.1]'(by omega)).1 : ℕ) = (P[j.1]'(by omega)).2.1 := by
      rw [hvs_get j.1 (by omega)]
    have hvc₁ : ((vs[j.1]'(by omega)).2 : ℕ) = (P[j.1]'(by omega)).2.2.1 := by
      rw [hvs_get j.1 (by omega)]
    have hvr₂ : ((vs[j.1 + 1]'(by omega)).1 : ℕ) = (P[j.1 + 1]'(by omega)).2.1 := by
      rw [hvs_get (j.1 + 1) (by omega)]
    have hvc₂ : ((vs[j.1 + 1]'(by omega)).2 : ℕ) = (P[j.1 + 1]'(by omega)).2.2.1 := by
      rw [hvs_get (j.1 + 1) (by omega)]
    have hhex : HasHexagon i (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) ∨
        HasHexagon i (vs[j.1 + 1]'(by omega)) (vs[j.1]'(by omega)) := by
      rw [← stepHasHex_iff, hvr₁, hvc₁, hvr₂, hvc₂]
      exact hsh
    rcases hhex with h₁ | h₂
    · exact ⟨_, _, h₁, by rw [hsu, hsv]⟩
    · exact ⟨_, _, h₂, by rw [hsu, hsv, Sym2.eq_swap]⟩
  have hEeq : E = hexEdgeSet i hC hR := by
    refine Finset.eq_of_subset_of_card_le hEsub ?_
    rw [hEcard, hJcard, hcnt, card_hexEdgeSet hC hR hHlen hHrow hVlen hVrow]
  have hcover : ∀ u v : Vertex i, HasHexagon i u v → s(u, v) ∈ p.edges := by
    intro u v huv
    have hmem : s(u, v) ∈ E := by
      rw [hEeq, mem_hexEdgeSet_iff]
      exact ⟨u, v, huv, rfl⟩
    simp only [E, Finset.mem_image] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    rw [← hj]
    exact List.getElem_mem _
  refine ⟨⟨hR, hC, hMrow', hHlen, hHrow, hVlen, hVrow, hboundEnd, ⟨_, hstart'⟩, ⟨_, hend'⟩⟩,
    vs.head hvs_ne, vs.getLast hvs_ne, hstart', hend', p, hp_path, hcover⟩

/-- Certificate extracted from a solution walk `p`. -/
private def certificateOf (i : WitnessEdgeHexagonsInstance) {s t : Vertex i}
    (p : (gridGraph i).Walk s t) : Certificate :=
  List.ofFn fun j : Fin p.support.length =>
    let u := p.support[j.1]
    let b := if hj : j.1 + 1 < p.support.length then
        let v := p.support[j.1 + 1]
        stepHasHex i.2.1 i.2.2 u.1 u.2 v.1 v.2
      else false
    (j.1, u.1, u.2, b)

/-- **Completeness.** A well-formed instance with a solution path passes `certificateOf`. -/
private theorem check_complete {i : WitnessEdgeHexagonsInstance} (hw : WellFormed i)
    {s t : Vertex i} (hs : IsStart i s) (ht : IsEnd i t) {p : (gridGraph i).Walk s t}
    (hp : p.IsPath) (hcover : ∀ u v : Vertex i, HasHexagon i u v → s(u, v) ∈ p.edges) :
    check i (certificateOf i p) = true := by
  obtain ⟨hR, hC, hMrow, hHlen, hHrow, hVlen, hVrow, hboundEnd, -, -⟩ := hw
  set P := certificateOf i p with hPdef
  have hPlen : P.length = p.support.length := by simp [P, certificateOf]
  have hPpos : 0 < P.length := by
    rw [hPlen, SimpleGraph.Walk.length_support]; omega
  have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
  have hPget : ∀ j (hj : j < P.length),
      P[j]'hj = (j, (p.support[j]'(hPlen ▸ hj)).1.1, (p.support[j]'(hPlen ▸ hj)).2.1,
        if hj' : j + 1 < p.support.length then
          stepHasHex i.2.1 i.2.2 (p.support[j]'(hPlen ▸ hj)).1 (p.support[j]'(hPlen ▸ hj)).2
            (p.support[j + 1]'hj').1 (p.support[j + 1]'hj').2
        else false) := by
    intro j hj
    simp only [P, certificateOf, List.getElem_ofFn]
  have hwfD : wfDims i = true := by
    simp only [wfDims, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hwfS : wfShape i = true := by
    simp only [wfShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨fun row hrow =>
      ⟨(hMrow row hrow).1, fun e he => Nat.lt_succ_of_le ((hMrow row hrow).2 e he)⟩,
      hHlen⟩, hHrow⟩, hVlen⟩, hVrow⟩
  have hwfI : wfInterior i = true := by
    simp only [wfInterior, List.all_eq_true, decide_eq_true_eq]
    intro row hrow e he
    obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hrow
    have hrlen : (i.1.tail.dropLast).length = rows i - 2 := by simp [rows]; omega
    have hrlt : r' + 1 < rows i := by omega
    have hrow_eq : (i.1.tail.dropLast)[r']'hr' = i.1[r' + 1]'hrlt := by
      rw [List.getElem_dropLast, List.getElem_tail]; rfl
    rw [hrow_eq] at he
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem he
    have hrowlen : (i.1[r' + 1]'hrlt).length = cols i := (hMrow _ (List.getElem_mem hrlt)).1
    have hclen : ((i.1[r' + 1]'hrlt).tail.dropLast).length = cols i - 2 := by
      simp [hrowlen]; omega
    have hclt : c' + 1 < (i.1[r' + 1]'hrlt).length := by omega
    have he_eq : ((i.1[r' + 1]'hrlt).tail.dropLast)[c']'hc' = (i.1[r' + 1]'hrlt)[c' + 1]'hclt := by
      rw [List.getElem_dropLast, List.getElem_tail]
    rw [he_eq]
    have hle3 : (i.1[r' + 1]'hrlt)[c' + 1]'hclt ≤ 3 :=
      (hMrow _ (List.getElem_mem hrlt)).2 _ (List.getElem_mem hclt)
    have hneEnd : ¬ IsEnd i (⟨r' + 1, hrlt⟩, ⟨c' + 1, hrowlen ▸ hclt⟩) := by
      intro hend
      have := hboundEnd _ hend
      dsimp at this
      omega
    have hmark : mark i (r' + 1) (c' + 1) = (i.1[r' + 1]'hrlt)[c' + 1]'hclt := by
      rw [mark, List.getD_eq_getElem _ _ hrlt, List.getD_eq_getElem _ _ hclt]
    simp only [IsEnd, hmark] at hneEnd
    omega
  have hbd : boundsOk i P = true := by
    simp only [boundsOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨hPne, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [hPget j hj]
    exact ⟨(p.support[j]'(hPlen ▸ hj)).1.isLt, (p.support[j]'(hPlen ▸ hj)).2.isLt⟩
  have hpath : pathOk i P = true := by
    simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have h0 : P.headD (0, 0, 0, false) = P[0]'hPpos := by
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hPpos]; rfl
    have hgl : P.getLastD (0, 0, 0, false) = P[P.length - 1]'(by omega) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hsup0 : p.support[0]'(hPlen ▸ hPpos) = s := by
      rw [← List.head_eq_getElem_zero p.support_ne_nil, SimpleGraph.Walk.head_support]
    have hsuplast : p.support[P.length - 1]'(by omega) = t := by
      have : p.support[p.support.length - 1]'(by rw [← hPlen]; omega) = t := by
        rw [← List.getLast_eq_getElem p.support_ne_nil, SimpleGraph.Walk.getLast_support]
      simp [hPlen]
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [h0, hPget 0 hPpos]
    · rw [h0, hPget 0 hPpos]
      dsimp only
      rw [hsup0]
      simp only [isStartMark, Bool.or_eq_true, decide_eq_true_eq]
      exact hs
    · intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hj' : j + 1 < P.length := by simp at hj; omega
      rw [List.getElem_zip, List.getElem_tail, hPget j (by omega), hPget (j + 1) hj']
      have hjS : j + 1 < p.support.length := hPlen ▸ hj'
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hjS, ↓reduceDIte]
      refine ⟨⟨trivial, ?_⟩, trivial⟩
      rw [← gridGraph_adj_iff]
      exact (List.isChain_iff_getElem.mp p.isChain_adj_support) j hjS
    · rw [hgl, hPget (P.length - 1) (by omega)]
      have hnot : ¬ (P.length - 1 + 1 < p.support.length) := by omega
      simp only [lastOk, isEndMark, hnot, ↓reduceDIte, Bool.not_false, Bool.and_true,
        Bool.or_eq_true, decide_eq_true_eq]
      rw [hsuplast]
      exact ht
    · intro e he
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not]
      intro e' he'
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem he
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he'
      rw [hPget a ha, hPget b hb]
      by_cases hab : a = b
      · left; exact hab
      · right
        have hne : p.support[a]'(hPlen ▸ ha) ≠ p.support[b]'(hPlen ▸ hb) := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
          have := @hinj ⟨a, hPlen ▸ ha⟩ ⟨b, hPlen ▸ hb⟩ heq
          exact hab (by simpa using congrArg Fin.val this)
        by_cases hr : ((p.support[a]'(hPlen ▸ ha)).1 : ℕ) = (p.support[b]'(hPlen ▸ hb)).1
        · right
          intro hc
          exact hne (Prod.ext (Fin.ext hr) (Fin.ext hc))
        · left; exact hr
    · -- Hexagon count equality.
      have hp_elen : p.edges.length = P.length - 1 := by
        rw [SimpleGraph.Walk.length_edges, hPlen, SimpleGraph.Walk.length_support]; omega
      set J : Finset (Fin (P.length - 1)) :=
        Finset.univ.filter fun j => (P[j.1]'(by omega)).2.2.2 = true with hJ
      have hlast_f : (P[P.length - 1]'(by omega)).2.2.2 = false := by
        rw [hPget (P.length - 1) (by omega)]
        have hnot : ¬ (P.length - 1 + 1 < p.support.length) := by omega
        simp only [hnot, ↓reduceDIte]
      have hJcard : J.card = (P.map (·.2.2.2)).count true :=
        card_filter_flag_eq_count hPpos hlast_f
      let E : Finset (Sym2 (Vertex i)) := J.image fun j => p.edges[j.1]'(hp_elen.symm ▸ j.isLt)
      have hEcard : E.card = J.card := by
        refine Finset.card_image_of_injOn fun a _ b _ hab => ?_
        have hnodup := hp.isTrail.edges_nodup
        rw [List.nodup_iff_injective_getElem] at hnodup
        have hfin := @hnodup ⟨a.1, hp_elen.symm ▸ a.isLt⟩ ⟨b.1, hp_elen.symm ▸ b.isLt⟩ hab
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      have hEeq : E = hexEdgeSet i hC hR := by
        ext e
        rw [mem_hexEdgeSet_iff]
        simp only [E, Finset.mem_image, hJ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [getElem_walk_edges p (hp_elen.symm ▸ j.isLt)]
          have hjS : j.1 + 1 < p.support.length := by omega
          rw [hPget j.1 (by omega)] at hj
          simp only [hjS, ↓reduceDIte] at hj
          rw [stepHasHex_iff] at hj
          rcases hj with h₁ | h₂
          · exact ⟨_, _, h₁, rfl⟩
          · exact ⟨_, _, h₂, Sym2.eq_swap⟩
        · rintro ⟨u, v, huv, rfl⟩
          have hmem : s(u, v) ∈ p.edges := hcover u v huv
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
          refine ⟨⟨j, hp_elen ▸ hj⟩, ?_, hjeq⟩
          have hjS : j + 1 < p.support.length := by omega
          rw [hPget j (by omega)]
          simp only [hjS, ↓reduceDIte]
          rw [stepHasHex_iff]
          rw [getElem_walk_edges p hj, Sym2.eq_iff] at hjeq
          rcases hjeq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · left; rwa [h₁, h₂]
          · right; rwa [h₁, h₂]
      rw [← hJcard, ← hEcard, hEeq, card_hexEdgeSet hC hR hHlen hHrow hVlen hVrow]
  simp [check, hwfD, hwfS, hwfI, hbd, hpath]

/-! ### The check on raw bit strings -/

/-- Transition of binary increment on canonical little-endian bit strings (`true` = carry). -/
private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

/-- Incrementing a canonical little-endian binary natural number. -/
private def incBits : List Bool → List Bool :=
  scan incStep (fun c => if c then [true] else []) true

/-- Incrementing the decoded value of any binary natural payload. -/
private def succRaw (a : List Bool) : List Bool :=
  incBits (FramedCNF.normalizeNat a)

/-- Testing `decodeNat a + 1 = decodeNat b` on raw binary payloads. -/
private def natSuccEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (succRaw a) = decodeNat b)

/-- Testing whether two framed lists have equally many frames. -/
private def sameLenRaw (xs ys : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

/-- Testing `P` on every frame of `xs` except the first and the last. -/
private def interiorAllRaw (P : List Bool → Bool) (xs : List Bool) : Bool :=
  all2 (fun _ elem tag => tag.isEmpty || P elem) [] (afterFrame xs)
    (marks (delimit [true]) (afterFrame (afterFrame xs)) ++ delimit [])

/-- Raw grid-dimension check. -/
private def wfDimsRaw (x : List Bool) : Bool :=
  let M := firstFrame x
  frameLt (encodeNat 1) M && frameLt (encodeNat 1) (firstFrame M)

/-- Raw table-shape and mark-bound check. -/
private def wfShapeRaw (x : List Bool) : Bool :=
  let M := firstFrame x
  let H := firstFrame (afterFrame x)
  let V := afterFrame (afterFrame x)
  let r₀ := firstFrame M
  allF (fun r₀ row => sameLenRaw row r₀ &&
      allF (fun _ e => decide (decodeNat e < decodeNat (encodeNat 4))) [] row) r₀ M &&
    sameLenRaw H M &&
    allF (fun r₀t row => sameLenRaw row r₀t) (afterFrame r₀) H &&
    sameLenRaw V (afterFrame M) &&
    allF (fun r₀ row => sameLenRaw row r₀) r₀ V

/-- Raw interior boundary check: no interior vertex has mark `≥ 2`. -/
private def wfInteriorRaw (x : List Bool) : Bool :=
  interiorAllRaw (fun row =>
    interiorAllRaw (fun e => decide (decodeNat e < decodeNat (encodeNat 2))) row) (firstFrame x)

/-- Raw bounds check on a single entry `e` against the mark matrix `M`. -/
private def entryInBoundsRaw (M e : List Bool) : Bool :=
  let r := firstFrame (afterFrame e)
  let c := firstFrame (afterFrame (afterFrame e))
  frameLt r M && frameLt c (firstFrame M)

/-- Raw nonemptiness and coordinate bounds check on the certificate `w`. -/
private def boundsRaw (x w : List Bool) : Bool :=
  !w.isEmpty && allF entryInBoundsRaw (firstFrame x) w

/-- Raw vertex-mark lookup at entry `e` in mark matrix `M`. -/
private def markRaw (M e : List Bool) : List Bool :=
  frameAt (firstFrame (afterFrame (afterFrame e)))
    (frameAt (firstFrame (afterFrame e)) M)

/-- Raw start-mark check (`1` or `3`). -/
private def isStartMarkRaw (m : List Bool) : Bool :=
  decide (decodeNat m = decodeNat (encodeNat 1)) ||
    decide (decodeNat m = decodeNat (encodeNat 3))

/-- Raw end-mark check (`2` or `3`). -/
private def isEndMarkRaw (m : List Bool) : Bool :=
  decide (decodeNat m = decodeNat (encodeNat 2)) ||
    decide (decodeNat m = decodeNat (encodeNat 3))

/-- Raw grid adjacency of two entries `e` and `e'`. -/
private def gridAdjRaw (e e' : List Bool) : Bool :=
  let r₁ := firstFrame (afterFrame e)
  let c₁ := firstFrame (afterFrame (afterFrame e))
  let r₂ := firstFrame (afterFrame e')
  let c₂ := firstFrame (afterFrame (afterFrame e'))
  (decide (decodeNat r₁ = decodeNat r₂) && (natSuccEqRaw c₁ c₂ || natSuccEqRaw c₂ c₁)) ||
    (decide (decodeNat c₁ = decodeNat c₂) && (natSuccEqRaw r₁ r₂ || natSuccEqRaw r₂ r₁))

/-- Raw Boolean lookup at `(r, c)` in a framed matrix `A` of Booleans. -/
private def cellBoolRaw (A r c : List Bool) : Bool :=
  (frameAt c (frameAt r A)).headD false

/-- Raw hexagon check on the step from entry `e` to entry `e'`. -/
private def stepHasHexRaw (H V e e' : List Bool) : Bool :=
  let r₁ := firstFrame (afterFrame e)
  let c₁ := firstFrame (afterFrame (afterFrame e))
  let r₂ := firstFrame (afterFrame e')
  let c₂ := firstFrame (afterFrame (afterFrame e'))
  (decide (decodeNat r₁ = decodeNat r₂) && natSuccEqRaw c₁ c₂ && cellBoolRaw H r₁ c₁) ||
    (decide (decodeNat r₁ = decodeNat r₂) && natSuccEqRaw c₂ c₁ && cellBoolRaw H r₂ c₂) ||
    (decide (decodeNat c₁ = decodeNat c₂) && natSuccEqRaw r₁ r₂ && cellBoolRaw V r₁ c₁) ||
    (decide (decodeNat c₁ = decodeNat c₂) && natSuccEqRaw r₂ r₁ && cellBoolRaw V r₂ c₂)

/-- Raw step check (when `e'` is nonempty) or last-entry check (when `e'` is the empty sentinel). -/
private def stepOrLastRaw (x e e' : List Bool) : Bool :=
  let M := firstFrame x
  let H := firstFrame (afterFrame x)
  let V := afterFrame (afterFrame x)
  let b := (afterFrame (afterFrame (afterFrame e))).headD false
  if e'.isEmpty then
    isEndMarkRaw (markRaw M e) && !b
  else
    natSuccEqRaw (firstFrame e) (firstFrame e') &&
      gridAdjRaw e e' &&
      (b == stepHasHexRaw H V e e')

/-- Raw pairwise vertex-distinctness check on entries `e` and `e'`. -/
private def distinctPairRaw (e e' : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame e')) ||
    !(decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame (afterFrame e'))) &&
      decide (decodeNat (firstFrame (afterFrame (afterFrame e))) =
        decodeNat (firstFrame (afterFrame (afterFrame e')))))

/-- One empty frame for each `true` bit in a framed list of Booleans. -/
private def boolMarked : List Bool → List Bool :=
  StreamScan.blocks [] (fun b => if b then [false] else []) fun _ => []

/-- One empty frame for each entry whose last bit (its hexagon flag) is `true`. -/
private def entryMarked : List Bool → List Bool :=
  StreamScan.blocks [] (fun _ => []) fun o => if o == some true then [false] else []

/-- Raw path, distinctness and hexagon-count check. -/
private def pathRaw (x w : List Bool) : Bool :=
  let M := firstFrame x
  let H := firstFrame (afterFrame x)
  let V := afterFrame (afterFrame x)
  let e₀ := firstFrame w
  (firstFrame e₀).isEmpty && isStartMarkRaw (markRaw M e₀) &&
    all2 stepOrLastRaw x w (afterFrame w ++ [false]) &&
    allF (fun w e => allF distinctPairRaw e w) w w &&
    sameLenRaw (entryMarked w) (boolMarked (unframeBits H) ++ boolMarked (unframeBits V))

/-- Raw check of an instance `x` and certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wfDimsRaw x && wfShapeRaw x && wfInteriorRaw x && boundsRaw x w && pathRaw x w

/-- **The verifier.** Both strings decode and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := WitnessEdgeHexagonsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem scan_incStep_false (l : List Bool) :
    scan incStep (fun c => if c then [true] else []) false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem incBits_encodeNat : ∀ n : ℕ, incBits (encodeNat n) = encodeNat (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn, TM2Recursive.encodeNat_eq_cons (by omega : n + 1 ≠ 0)]
      by_cases hodd : n % 2 = 1
      · have h1 : (n + 1) % 2 = 0 := by omega
        have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
        simp only [incBits, hodd, decide_true, scan, incStep, List.singleton_append, h1,
          show decide (0 = 1) = false from rfl, h2]
        exact congrArg (false :: ·) (ih (n / 2) (by omega))
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : (n + 1) / 2 = n / 2 := by omega
        have h0 : decide (n % 2 = 1) = false := by simp [hodd]
        simp only [incBits, h0, scan, incStep, List.singleton_append, scan_incStep_false, h1,
          decide_true, h2]

private theorem decodeNat_succRaw (a : List Bool) : decodeNat (succRaw a) = decodeNat a + 1 := by
  rw [succRaw, FramedCNF.normalizeNat_eq_encode_decode, incBits_encodeNat, decode_encodeNat]

private theorem natSuccEqRaw_eq (a b : List Bool) :
    natSuccEqRaw a b = decide (decodeNat a + 1 = decodeNat b) := by
  rw [natSuccEqRaw, decodeNat_succRaw]

/-- Exposing the frame payloads of a decoded list. -/
private theorem list_parts {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem sameLenRaw_frames (bs cs : List (List Bool)) :
    sameLenRaw (bs.map delimit).flatten (cs.map delimit).flatten =
      decide (bs.length = cs.length) := by
  simp [sameLenRaw, all2_frames]

private theorem sameLenRaw_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {as : List α} {bs : List β}
    (hx : bitDecode (α := List α) xs = some as) (hy : bitDecode (α := List β) ys = some bs) :
    sameLenRaw xs ys = decide (as.length = bs.length) := by
  obtain ⟨xb, rfl, hfx⟩ := list_parts hx
  obtain ⟨yb, rfl, hfy⟩ := list_parts hy
  rw [sameLenRaw_frames, hfx.length_eq, hfy.length_eq]

private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

private theorem zip_replicate_dropLast {α : Type} (P : α → Bool) :
    ∀ (x : α) (xs : List α),
      ((x :: xs).zip (List.replicate xs.length [true] ++ [[]])).all
        (fun q => q.2.isEmpty || P q.1) = (x :: xs).dropLast.all P
  | _, [] => rfl
  | x, y :: xs => by
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.zip_cons_cons,
      List.all_cons, List.isEmpty_cons, Bool.false_or, List.dropLast_cons_of_ne_nil
        (List.cons_ne_nil y xs)]
    exact congrArg (P x && ·) (zip_replicate_dropLast P y xs)

private theorem all_dropLast_forall₂ {α β : Type} {R : α → β → Prop} {P : α → Bool} {Q : β → Bool} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      (∀ a b, R a b → b ∈ ys.dropLast → P a = Q b) →
      xs.dropLast.all P = ys.dropLast.all Q
  | [], [], .nil, _ => rfl
  | [_], [_], .cons _ .nil, _ => rfl
  | _ :: _ :: _, _ :: _ :: _, .cons hab (.cons hcd h), hPQ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.all_cons]
    rw [hPQ _ _ hab (by simp), all_dropLast_forall₂ (.cons hcd h)
      (fun a b hr hb => hPQ a b hr (by simp [hb]))]

private theorem interiorAllRaw_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → Bool} {Q : α → Bool} {xs : List Bool} {as : List α}
    (h : bitDecode (α := List α) xs = some as) (hlen : 2 ≤ as.length)
    (hPQ : ∀ b a, bitDecode (α := α) b = some a → a ∈ as.tail.dropLast → P b = Q a) :
    interiorAllRaw P xs = as.tail.dropLast.all Q := by
  obtain ⟨bs, rfl, hf⟩ := list_parts h
  cases hf with
  | nil => simp at hlen
  | @cons b₀ a₀ bs₁ as₁ _ hf₁ =>
    cases hf₁ with
    | nil => simp at hlen
    | @cons b₁ a₁ bs₂ as₂ hb₁ hf₂ =>
      have hmarks : marks (delimit [true]) (bs₂.map delimit).flatten ++ delimit [] =
          ((List.replicate bs₂.length [true] ++ [[]]).map delimit).flatten := by
        rw [marks_frames]
        simp [List.map_replicate]
      rw [interiorAllRaw]
      simp only [List.map_cons, List.flatten_cons, afterFrame_delimit]
      rw [hmarks, ← List.flatten_cons, ← List.map_cons, all2_frames]
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil,
        decide_true, Bool.true_and, zip_replicate_dropLast]
      exact all_dropLast_forall₂ (R := fun b a => bitDecode (α := α) b = some a)
        (.cons hb₁ hf₂) (fun b a hr hm => hPQ b a hr hm)

private theorem wfDimsRaw_eq {x : List Bool} {i : WitnessEdgeHexagonsInstance}
    (hx : bitDecode x = some i) : wfDimsRaw x = wfDims i := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨hM, -⟩ := decode_pair_fields hx
  obtain ⟨bs, hMraw, hfb⟩ := list_parts hM
  simp only [wfDimsRaw, wfDims, rows, cols, frameLt_decode hM, decode_encodeNat]
  cases hfb with
  | nil => simp [hMraw]
  | @cons b₀ r₀ bs' rs' hb₀ _ =>
    simp only [hMraw, List.map_cons, List.flatten_cons, firstFrame_delimit, List.headD_cons]
    rw [frameLt_decode hb₀, decode_encodeNat]
    rfl

private theorem wfShapeRaw_eq {x : List Bool} {i : WitnessEdgeHexagonsInstance}
    (hx : bitDecode x = some i) (hD : wfDims i = true) : wfShapeRaw x = wfShape i := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hH, hV⟩ := decode_pair_fields hx₁
  simp only [wfDims, rows, cols, Bool.and_eq_true] at hD
  obtain ⟨bs, hMraw, hfb⟩ := list_parts hM
  cases hfb with
  | nil => simp at hD
  | @cons b₀ r₀ bs' rs' hb₀ hfb' =>
    have hr₀ : bitDecode (α := List ℕ) b₀ = some r₀ := hb₀
    obtain ⟨es, hb₀raw, hfe⟩ := list_parts hr₀
    cases hfe with
    | nil => simp at hD
    | @cons e₀ n₀ es' ns' _ hfe' =>
      have hfirstM : firstFrame (firstFrame x) = b₀ := by simp [hMraw]
      have hafterM : afterFrame (firstFrame x) = (bs'.map delimit).flatten := by simp [hMraw]
      have hM' : bitDecode (α := List (List ℕ)) (afterFrame (firstFrame x)) = some rs' := by
        rw [hafterM]
        change (undelimitBlocks (bs'.map delimit).flatten).bind (List.mapM bitDecode) = some rs'
        rw [undelimitBlocks_flatten_delimit]
        exact List.mapM_eq_some_iff_forall₂.mpr hfb'
      have hafterR0 : afterFrame b₀ = (es'.map delimit).flatten := by simp [hb₀raw]
      have hR0' : bitDecode (α := List ℕ) (afterFrame b₀) = some ns' := by
        rw [hafterR0]
        change (undelimitBlocks (es'.map delimit).flatten).bind (List.mapM bitDecode) = some ns'
        rw [undelimitBlocks_flatten_delimit]
        exact List.mapM_eq_some_iff_forall₂.mpr hfe'
      simp only [wfShapeRaw, wfShape, rows, cols, hfirstM, List.headD_cons]
      have h1 : allF (fun r₀ row => sameLenRaw row r₀ &&
            allF (fun _ e => decide (decodeNat e < decodeNat (encodeNat 4))) [] row)
          b₀ (firstFrame x) =
          ((n₀ :: ns') :: rs').all (fun row => decide (row.length = (n₀ :: ns').length) &&
            row.all fun e => decide (e < 4)) := by
        refine allF_decode hM fun b row hb => ?_
        rw [sameLenRaw_decode hb hr₀, allF_decode hb (Q := fun e => decide (e < 4))]
        intro eb e he
        rw [(Option.some.inj he : decodeNat eb = e), decode_encodeNat]
      have h2 : sameLenRaw (firstFrame (afterFrame x)) (firstFrame x) =
          decide (H.length = ((n₀ :: ns') :: rs').length) := sameLenRaw_decode hH hM
      have h3 : allF (fun r₀t row => sameLenRaw row r₀t) (afterFrame b₀)
          (firstFrame (afterFrame x)) =
          H.all fun row => decide (row.length = (n₀ :: ns').length - 1) := by
        refine allF_decode hH fun b row hb => ?_
        rw [sameLenRaw_decode hb hR0']
        simp
      have h4 : sameLenRaw (afterFrame (afterFrame x)) (afterFrame (firstFrame x)) =
          decide (V.length = ((n₀ :: ns') :: rs').length - 1) := by
        rw [sameLenRaw_decode hV hM']
        simp
      have h5 : allF (fun r₀ row => sameLenRaw row r₀) b₀ (afterFrame (afterFrame x)) =
          V.all fun row => decide (row.length = (n₀ :: ns').length) :=
        allF_decode hV fun b row hb => sameLenRaw_decode hb hr₀
      rw [h1, h2, h3, h4, h5]
      rfl

private theorem wfInteriorRaw_eq {x : List Bool} {i : WitnessEdgeHexagonsInstance}
    (hx : bitDecode x = some i) (hD : wfDims i = true) (hS : wfShape i = true) :
    wfInteriorRaw x = wfInterior i := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨hM, -⟩ := decode_pair_fields hx
  simp only [wfDims, wfShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hD hS
  simp only [rows, cols] at hD hS
  rw [wfInteriorRaw, wfInterior]
  dsimp only
  refine interiorAllRaw_decode hM (by omega) fun b row hb hmem => ?_
  have hrowin : row ∈ M := List.mem_of_mem_tail (List.mem_of_mem_dropLast hmem)
  have hrowlen : row.length = (M.headD []).length := (hS.1.1.1.1 row hrowin).1
  refine interiorAllRaw_decode hb (by omega) fun eb e he _ => ?_
  rw [(Option.some.inj he : decodeNat eb = e), decode_encodeNat]

private theorem decode_entry_fields {p : List Bool} {e : Entry} (h : bitDecode p = some e) :
    decodeNat (firstFrame p) = e.1 ∧
      decodeNat (firstFrame (afterFrame p)) = e.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame p))) = e.2.2.1 ∧
      afterFrame (afterFrame (afterFrame p)) = [e.2.2.2] := by
  obtain ⟨idx, r, c, b⟩ := e
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  obtain ⟨h5, h6⟩ := decode_pair_fields h4
  exact ⟨Option.some.inj h1, Option.some.inj h3, Option.some.inj h5, bool_eq_of_decode h6⟩

private theorem entry_ne_nil {p : List Bool} {e : Entry} (h : bitDecode p = some e) :
    p.isEmpty = false := by
  obtain ⟨idx, rest, rfl, -, -⟩ := decoded_pair_parts h
  cases idx <;> rfl

private theorem boundsRaw_eq {x w : List Bool} {i : WitnessEdgeHexagonsInstance} {P : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some P) (hD : wfDims i = true) :
    boundsRaw x w = boundsOk i P := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨hM, -⟩ := decode_pair_fields hx
  simp only [wfDims, rows, cols, Bool.and_eq_true] at hD
  obtain ⟨bs, hMraw, hfb⟩ := list_parts hM
  cases hfb with
  | nil => simp at hD
  | @cons b₀ r₀ bs' rs' hb₀ _ =>
    obtain ⟨ps, rfl, hfp⟩ := list_parts hw
    have hempty : ((ps.map delimit).flatten).isEmpty = P.isEmpty := by
      cases hfp with
      | nil => rfl
      | @cons p e ps' P' _ _ =>
        cases p <;> simp [delimit]
    rw [boundsRaw, boundsOk, hempty]
    congr 1
    refine allF_decode hw fun p e hp => ?_
    obtain ⟨-, hr, hc, -⟩ := decode_entry_fields hp
    have hfirstM : firstFrame (firstFrame x) = b₀ := by simp [hMraw]
    simp only [entryInBoundsRaw, hfirstM, frameLt_decode hM, frameLt_decode hb₀, hr, hc, rows, cols,
      List.headD_cons]
    rfl

private theorem markRaw_eq {Mraw p : List Bool} {M : List (List ℕ)} {e : Entry}
    (hM : bitDecode Mraw = some M) (hp : bitDecode p = some e)
    (hrows : ∀ row ∈ M, row.length = (M.headD []).length)
    (hr : e.2.1 < M.length) (hc : e.2.2.1 < (M.headD []).length) :
    decodeNat (markRaw Mraw p) = (M.getD e.2.1 []).getD e.2.2.1 0 := by
  obtain ⟨-, er, ec, -⟩ := decode_entry_fields hp
  have hrow : bitDecode (α := List ℕ) (frameAt (firstFrame (afterFrame p)) Mraw) =
      some (M[e.2.1]'hr) := by
    have := frameAt_decode hM (er.symm ▸ hr)
    simpa [er] using this
  have hclt : e.2.2.1 < (M[e.2.1]'hr).length := by
    rw [hrows _ (List.getElem_mem hr)]; exact hc
  have hcell : bitDecode (α := ℕ)
      (frameAt (firstFrame (afterFrame (afterFrame p)))
        (frameAt (firstFrame (afterFrame p)) Mraw)) =
      some ((M[e.2.1]'hr)[e.2.2.1]'hclt) := by
    have := frameAt_decode hrow (ec.symm ▸ hclt)
    simpa [ec] using this
  rw [markRaw, Option.some.inj hcell, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hclt]

private theorem cellBoolRaw_eq {Araw rb cb : List Bool} {A : List (List Bool)}
    (hA : bitDecode Araw = some A) (hr : decodeNat rb < A.length)
    (hc : decodeNat cb < (A[decodeNat rb]'hr).length) :
    cellBoolRaw Araw rb cb = (A.getD (decodeNat rb) []).getD (decodeNat cb) false := by
  have hrow := frameAt_decode hA hr
  have hcell := frameAt_decode hrow hc
  rw [cellBoolRaw, bool_eq_of_decode hcell, List.headD_cons,
    List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]

private theorem stepHasHexRaw_eq {Hraw Vraw p p' : List Bool} {H V : List (List Bool)}
    {R C : ℕ} {e e' : Entry}
    (hH : bitDecode Hraw = some H) (hV : bitDecode Vraw = some V)
    (hHlen : H.length = R) (hHrow : ∀ row ∈ H, row.length = C - 1)
    (hVlen : V.length = R - 1) (hVrow : ∀ row ∈ V, row.length = C)
    (hp : bitDecode p = some e) (hp' : bitDecode p' = some e')
    (hr₁ : e.2.1 < R) (hc₁ : e.2.2.1 < C) (hr₂ : e'.2.1 < R) (hc₂ : e'.2.2.1 < C) :
    stepHasHexRaw Hraw Vraw p p' = stepHasHex H V e.2.1 e.2.2.1 e'.2.1 e'.2.2.1 := by
  obtain ⟨-, er₁, ec₁, -⟩ := decode_entry_fields hp
  obtain ⟨-, er₂, ec₂, -⟩ := decode_entry_fields hp'
  simp only [stepHasHexRaw, stepHasHex, natSuccEqRaw_eq, er₁, ec₁, er₂, ec₂]
  congr 1
  · congr 1
    · congr 1
      · by_cases h : e.2.1 = e'.2.1 ∧ e.2.2.1 + 1 = e'.2.2.1
        · have h1 : decodeNat (firstFrame (afterFrame p)) < H.length := by omega
          have h2 : decodeNat (firstFrame (afterFrame (afterFrame p))) <
              (H[decodeNat (firstFrame (afterFrame p))]'h1).length := by
            rw [hHrow _ (List.getElem_mem h1)]; omega
          simp only [h.1, h.2, decide_true, Bool.true_and, cellBoolRaw_eq hH h1 h2, er₁, ec₁]
        · have hf : (decide (e.2.1 = e'.2.1) && decide (e.2.2.1 + 1 = e'.2.2.1)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
            tauto
          simp [hf]
      · by_cases h : e.2.1 = e'.2.1 ∧ e'.2.2.1 + 1 = e.2.2.1
        · have h1 : decodeNat (firstFrame (afterFrame p')) < H.length := by omega
          have h2 : decodeNat (firstFrame (afterFrame (afterFrame p'))) <
              (H[decodeNat (firstFrame (afterFrame p'))]'h1).length := by
            rw [hHrow _ (List.getElem_mem h1)]; omega
          simp only [h.1, h.2, decide_true, Bool.true_and, cellBoolRaw_eq hH h1 h2, er₂, ec₂]
        · have hf : (decide (e.2.1 = e'.2.1) && decide (e'.2.2.1 + 1 = e.2.2.1)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
            tauto
          simp [hf]
    · by_cases h : e.2.2.1 = e'.2.2.1 ∧ e.2.1 + 1 = e'.2.1
      · have h1 : decodeNat (firstFrame (afterFrame p)) < V.length := by omega
        have h2 : decodeNat (firstFrame (afterFrame (afterFrame p))) <
            (V[decodeNat (firstFrame (afterFrame p))]'h1).length := by
          rw [hVrow _ (List.getElem_mem h1)]; omega
        simp only [h.1, h.2, decide_true, Bool.true_and, cellBoolRaw_eq hV h1 h2, er₁, ec₁]
      · have hf : (decide (e.2.2.1 = e'.2.2.1) && decide (e.2.1 + 1 = e'.2.1)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        simp [hf]
  · by_cases h : e.2.2.1 = e'.2.2.1 ∧ e'.2.1 + 1 = e.2.1
    · have h1 : decodeNat (firstFrame (afterFrame p')) < V.length := by omega
      have h2 : decodeNat (firstFrame (afterFrame (afterFrame p'))) <
          (V[decodeNat (firstFrame (afterFrame p'))]'h1).length := by
        rw [hVrow _ (List.getElem_mem h1)]; omega
      simp only [h.1, h.2, decide_true, Bool.true_and, cellBoolRaw_eq hV h1 h2, er₂, ec₂]
    · have hf : (decide (e.2.2.1 = e'.2.2.1) && decide (e'.2.1 + 1 = e.2.1)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        tauto
      simp [hf]

private theorem all2_step_last {P : List Bool → List Bool → Bool}
    {S : Entry → Entry → Bool} {L : Entry → Bool} :
    ∀ {ps : List (List Bool)} {es : List Entry},
      List.Forall₂ (fun p e => bitDecode (α := Entry) p = some e) ps es →
      (∀ p p' e e', bitDecode p = some e → bitDecode p' = some e' → e ∈ es → e' ∈ es →
        P p p' = S e e') →
      (∀ p e, bitDecode p = some e → e ∈ es → P p [] = L e) →
      es ≠ [] →
      ((ps.zip (ps.tail ++ [[]])).all fun q => P q.1 q.2) =
        ((es.zip es.tail).all (fun q => S q.1 q.2) && L (es.getLastD (0, 0, 0, false)))
  | [], [], .nil, _, _, hne => (hne rfl).elim
  | [p], [e], .cons hpe .nil, _, hL, _ => by
    simp [hL p e hpe (by simp)]
  | p₁ :: p₂ :: ps, e₁ :: e₂ :: es, .cons hp₁ (.cons hp₂ hf), hS, hL, _ => by
    have ih := all2_step_last (.cons hp₂ hf)
      (fun a b c d ha hb hc hd => hS a b c d ha hb (List.mem_cons_of_mem _ hc)
        (List.mem_cons_of_mem _ hd))
      (fun a c ha hc => hL a c ha (List.mem_cons_of_mem _ hc))
      (List.cons_ne_nil e₂ es)
    have hgl : (e₁ :: e₂ :: es).getLastD (0, 0, 0, false) =
        (e₂ :: es).getLastD (0, 0, 0, false) := rfl
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons, hgl] at ih ⊢
    rw [hS p₁ p₂ e₁ e₂ hp₁ hp₂ (by simp) (by simp), ih, Bool.and_assoc]

private theorem entryMarked_eq {w : List Bool} {P : Certificate}
    (hw : bitDecode (α := Certificate) w = some P) :
    entryMarked w =
      ((List.replicate ((P.map (·.2.2.2)).count true) ([] : List Bool)).map delimit).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts hw
  clear hw
  induction hf with
  | nil => simp [entryMarked]
  | @cons p e ps P hpe _ ih =>
    obtain ⟨idx, r, c, b⟩ := e
    obtain ⟨p₁, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hpe
    obtain ⟨p₂, r₂, rfl, -, hr₂⟩ := decoded_pair_parts hr₁
    obtain ⟨p₃, r₃, rfl, -, hr₃⟩ := decoded_pair_parts hr₂
    rw [bool_eq_of_decode hr₃]
    have hlast : (delimit p₁ ++ (delimit p₂ ++ (delimit p₃ ++ [b]))).getLast? = some b := by
      simp
    have hfm : (delimit p₁ ++ (delimit p₂ ++ (delimit p₃ ++ [b]))).flatMap
        (fun _ => ([] : List Bool)) = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    simp only [List.map_cons, List.flatten_cons, entryMarked, blocks_frame, List.nil_append,
      hfm, hlast] at ih ⊢
    rw [ih]
    cases b <;> simp [List.replicate_succ, delimit]

private theorem boolMarked_unframe_eq {a : List Bool} {A : List (List Bool)}
    (hA : bitDecode (α := List (List Bool)) a = some A) :
    boolMarked (unframeBits a) =
      ((List.replicate (A.flatten.count true) ([] : List Bool)).map delimit).flatten := by
  obtain ⟨rs, rfl, hrs⟩ := list_parts hA
  rw [unframeBits_frames]
  have hrow : ∀ {r : List Bool} {row : List Bool},
      bitDecode (α := List Bool) r = some row →
      r = (row.map fun b => delimit [b]).flatten := by
    intro r row hr
    obtain ⟨bs, rfl, hbs⟩ := list_parts hr
    clear hr
    induction hbs with
    | nil => rfl
    | cons hb _ ih => rw [bool_eq_of_decode hb]; simp [ih]
  have hflat : rs.flatten = (A.flatten.map fun b => delimit [b]).flatten := by
    clear hA
    induction hrs with
    | nil => rfl
    | cons hr _ ih => simp [hrow hr, ih]
  rw [hflat]
  generalize A.flatten = bs
  induction bs with
  | nil => simp [boolMarked]
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, boolMarked, blocks_frame, List.nil_append,
      List.append_nil] at ih ⊢
    rw [ih]
    cases b <;> simp [List.replicate_succ, delimit]

private theorem pathRaw_eq {x w : List Bool} {i : WitnessEdgeHexagonsInstance} {P : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some P)
    (hD : wfDims i = true) (hS : wfShape i = true) (hB : boundsOk i P = true) :
    pathRaw x w = pathOk i P := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hH, hV⟩ := decode_pair_fields hx₁
  simp only [wfDims, wfShape, boundsOk, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at hD hS hB
  simp only [rows, cols] at hD hS hB
  obtain ⟨⟨⟨⟨hMrow, hHlen⟩, hHrow⟩, hVlen⟩, hVrow⟩ := hS
  have hMrows : ∀ row ∈ M, row.length = (M.headD []).length := fun row hr => (hMrow row hr).1
  have hbounds : ∀ e ∈ P, e.2.1 < M.length ∧ e.2.2.1 < (M.headD []).length := hB.2
  obtain ⟨ps, rfl, hfp⟩ := list_parts hw
  cases hfp with
  | nil => exact (hB.1 rfl).elim
  | @cons p₀ e₀ ps' P' hp₀ hfp' =>
    have hfp_all : List.Forall₂ (fun p e => bitDecode (α := Entry) p = some e)
        (p₀ :: ps') (e₀ :: P') := .cons hp₀ hfp'
    have hfirstW : firstFrame ((p₀ :: ps').map delimit).flatten = p₀ := by simp
    have h0idx : (firstFrame p₀).isEmpty = decide (e₀.1 = 0) := by
      obtain ⟨eidx, -, -, -⟩ := decode_entry_fields hp₀
      rw [← eidx, Bool.eq_iff_iff]
      simp [List.isEmpty_iff, decodeNat_eq_zero_iff]
    have h0start : isStartMarkRaw (markRaw (firstFrame x) p₀) =
        isStartMark (mark (M, H, V) e₀.2.1 e₀.2.2.1) := by
      have hm := markRaw_eq hM hp₀ hMrows (hbounds e₀ (by simp)).1 (hbounds e₀ (by simp)).2
      simp only [isStartMarkRaw, isStartMark, mark, hm, decode_encodeNat]
      rfl
    have hall2 : all2 stepOrLastRaw x ((p₀ :: ps').map delimit).flatten
        (afterFrame ((p₀ :: ps').map delimit).flatten ++ [false]) =
        (((e₀ :: P').zip (e₀ :: P').tail).all (fun q => stepOk H V q.1 q.2) &&
          lastOk (M, H, V) ((e₀ :: P').getLastD (0, 0, 0, false))) := by
      have htail : afterFrame ((p₀ :: ps').map delimit).flatten ++ [false] =
          ((ps' ++ [[]]).map delimit).flatten := by simp [delimit]
      rw [htail, all2_frames]
      have hlen : (p₀ :: ps').length = (ps' ++ [[]]).length := by simp
      simp only [hlen, decide_true, Bool.true_and]
      refine all2_step_last hfp_all ?_ ?_ (List.cons_ne_nil e₀ P')
      · intro p p' e e' hp hp' he he'
        obtain ⟨ei₁, er₁, ec₁, eb₁⟩ := decode_entry_fields hp
        obtain ⟨ei₂, er₂, ec₂, -⟩ := decode_entry_fields hp'
        have hne : p'.isEmpty = false := entry_ne_nil hp'
        have hsh := stepHasHexRaw_eq hH hV hHlen hHrow hVlen hVrow hp hp'
          (hbounds e he).1 (hbounds e he).2 (hbounds e' he').1 (hbounds e' he').2
        simp only [stepOrLastRaw, stepOk, gridAdjRaw, gridAdj, natSuccEqRaw_eq, hne,
          Bool.false_eq_true, ↓reduceIte, ei₁, er₁, ec₁, eb₁, ei₂, er₂, ec₂, List.headD_cons, hsh]
      · intro p e hp he
        obtain ⟨-, -, -, eb⟩ := decode_entry_fields hp
        have hm := markRaw_eq hM hp hMrows (hbounds e he).1 (hbounds e he).2
        simp only [stepOrLastRaw, lastOk, isEndMarkRaw, isEndMark, List.isEmpty_nil, ↓reduceIte,
          eb, List.headD_cons, mark, hm, decode_encodeNat]
        rfl
    have hdist : allF (fun w e => allF distinctPairRaw e w)
        ((p₀ :: ps').map delimit).flatten ((p₀ :: ps').map delimit).flatten =
        (e₀ :: P').all fun e => (e₀ :: P').all fun e' =>
          decide (e.1 = e'.1) || !(decide (e.2.1 = e'.2.1) && decide (e.2.2.1 = e'.2.2.1)) := by
      refine allF_decode hw fun p e hp => ?_
      refine allF_decode hw fun p' e' hp' => ?_
      obtain ⟨ei₁, er₁, ec₁, -⟩ := decode_entry_fields hp
      obtain ⟨ei₂, er₂, ec₂, -⟩ := decode_entry_fields hp'
      simp only [distinctPairRaw, ei₁, er₁, ec₁, ei₂, er₂, ec₂]
    have hcnt : sameLenRaw (entryMarked ((p₀ :: ps').map delimit).flatten)
        (boolMarked (unframeBits (firstFrame (afterFrame x))) ++
          boolMarked (unframeBits (afterFrame (afterFrame x)))) =
        decide (((e₀ :: P').map (·.2.2.2)).count true =
          H.flatten.count true + V.flatten.count true) := by
      rw [entryMarked_eq hw, boolMarked_unframe_eq hH, boolMarked_unframe_eq hV,
        ← List.flatten_append, ← List.map_append, sameLenRaw_frames]
      simp
    simp only [pathRaw, pathOk, hfirstW, h0idx, h0start, hall2, hdist, hcnt, List.headD_cons]
    rfl

/-- On a decoded instance and certificate, the raw check agrees with `check`. -/
private theorem checkRaw_eq {x w : List Bool} {i : WitnessEdgeHexagonsInstance} {P : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some P) : checkRaw x w = check i P := by
  simp only [checkRaw, check]
  rw [wfDimsRaw_eq hx]
  cases hD : wfDims i with
  | false => simp
  | true =>
    simp only [Bool.true_and, wfShapeRaw_eq hx hD]
    cases hS : wfShape i with
    | false => simp
    | true =>
      simp only [Bool.true_and, wfInteriorRaw_eq hx hD hS]
      cases hI : wfInterior i with
      | false => simp
      | true =>
        simp only [Bool.true_and, boundsRaw_eq hx hw hD]
        cases hB : boundsOk i P with
        | false => simp
        | true =>
          simp only [Bool.true_and, pathRaw_eq hx hw hD hS hB]

/-! ### The verifier is polynomial-time -/

private theorem polySuccRaw : IsPolyTime succRaw :=
  FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp (polyScan _ _ _)

private theorem polyNatSuccEq {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => natSuccEqRaw (a s) (b s) :=
  polyNatEq (ha.comp polySuccRaw) hb

private theorem polySameLen {xs ys : List Bool → List Bool} (hxs : IsPolyTime xs)
    (hys : IsPolyTime ys) : IsPolyTime fun s => sameLenRaw (xs s) (ys s) :=
  polyAll2 (P := fun _ _ _ => true) (combine (fun _ _ => true) polyIsEmpty polyIsEmpty)
    (polyConst []) hxs hys

private theorem polyInteriorAll {P : List Bool → Bool} {xs : List Bool → List Bool}
    (hP : IsPolyTime P) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => interiorAllRaw P (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hQ : IsPolyTime fun s => (fun _ elem tag => tag.isEmpty || P elem)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty) ((hA.comp hF).comp hP)
  have hxs₁ := hxs.comp hA
  have hmarks : IsPolyTime (marks (delimit [true])) :=
    polyBlocks [] (fun _ => []) (fun _ => delimit [true])
  have htags := polyAppend ((hxs₁.comp hA).comp hmarks) (polyConst (delimit []))
  exact polyAll2 hQ (polyConst []) hxs₁ htags

private theorem polyMarkRaw {M e : List Bool → List Bool} (hM : IsPolyTime M)
    (he : IsPolyTime e) : IsPolyTime fun s => markRaw (M s) (e s) :=
  polyFrameAt (((he.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
    (polyFrameAt ((he.comp polyAfterFrame).comp polyFirstFrame) hM)

private theorem polyIsStartMark {m : List Bool → List Bool} (hm : IsPolyTime m) :
    IsPolyTime fun s => isStartMarkRaw (m s) :=
  combine Bool.or (polyNatEq hm (polyConst (encodeNat 1)))
    (polyNatEq hm (polyConst (encodeNat 3)))

private theorem polyIsEndMark {m : List Bool → List Bool} (hm : IsPolyTime m) :
    IsPolyTime fun s => isEndMarkRaw (m s) :=
  combine Bool.or (polyNatEq hm (polyConst (encodeNat 2)))
    (polyNatEq hm (polyConst (encodeNat 3)))

private theorem polyCellBool {A r c : List Bool → List Bool} (hA : IsPolyTime A)
    (hr : IsPolyTime r) (hc : IsPolyTime c) : IsPolyTime fun s => cellBoolRaw (A s) (r s) (c s) :=
  polyHead (polyFrameAt hc (polyFrameAt hr hA))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hM := hX.comp hF
  have hH := (hX.comp hA).comp hF
  have hV := (hX.comp hA).comp hA
  have hR0 := hM.comp hF
  -- `wfDimsRaw`
  have hwfD : IsPolyTime fun s => wfDimsRaw (X s) :=
    combine Bool.and (polyFrameLt (polyConst (encodeNat 1)) hM)
      (polyFrameLt (polyConst (encodeNat 1)) hR0)
  -- `wfShapeRaw`
  have hMRow : IsPolyTime fun s => (fun r₀ row => sameLenRaw row r₀ &&
      allF (fun _ e => decide (decodeNat e < decodeNat (encodeNat 4))) [] row)
      (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySameLen hA hF)
      (polyAllF (polyNatLt hA (polyConst (encodeNat 4))) (polyConst []) hA)
  have hLenF : IsPolyTime fun s => sameLenRaw (afterFrame s) (firstFrame s) :=
    polySameLen hA hF
  have hwfS : IsPolyTime fun s => wfShapeRaw (X s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hMRow hR0 hM)
      (polySameLen hH hM))
      (polyAllF hLenF (hR0.comp hA) hH))
      (polySameLen hV (hM.comp hA)))
      (polyAllF hLenF hR0 hV)
  -- `wfInteriorRaw`
  have hId : IsPolyTime (fun s : List Bool => s) := by
    have h := StreamScan.polyDelimit.comp polyFirstFrame
    convert h using 2 with s
    simpa [Function.comp_def] using (firstFrame_delimit s []).symm
  have hIntRow : IsPolyTime fun row =>
      interiorAllRaw (fun e => decide (decodeNat e < decodeNat (encodeNat 2))) row :=
    polyInteriorAll (polyNatLt hId (polyConst (encodeNat 2))) hId
  have hwfI : IsPolyTime fun s => wfInteriorRaw (X s) :=
    polyInteriorAll hIntRow hM
  -- `boundsRaw`
  have hInB : IsPolyTime fun s => entryInBoundsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt ((hA.comp hA).comp hF) hF)
      (polyFrameLt (((hA.comp hA).comp hA).comp hF) (hF.comp hF))
  have hB : IsPolyTime fun s => boundsRaw (X s) (W s) :=
    combine Bool.and (polyNotB (hW.comp polyIsEmpty)) (polyAllF hInB hM hW)
  -- `pathRaw`
  -- On `s = delimit x ++ delimit e ++ e'`:
  have hXs := hF
  have hEs := hA.comp hF
  have hE's := hA.comp hA
  have hMs := hXs.comp hF
  have hHs := (hXs.comp hA).comp hF
  have hVs := (hXs.comp hA).comp hA
  have hr₁ := (hEs.comp hA).comp hF
  have hc₁ := ((hEs.comp hA).comp hA).comp hF
  have hr₂ := (hE's.comp hA).comp hF
  have hc₂ := ((hE's.comp hA).comp hA).comp hF
  have hb := polyHead (((hEs.comp hA).comp hA).comp hA)
  have hGridAdj : IsPolyTime fun s => gridAdjRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or
      (combine Bool.and (polyNatEq hr₁ hr₂)
        (combine Bool.or (polyNatSuccEq hc₁ hc₂) (polyNatSuccEq hc₂ hc₁)))
      (combine Bool.and (polyNatEq hc₁ hc₂)
        (combine Bool.or (polyNatSuccEq hr₁ hr₂) (polyNatSuccEq hr₂ hr₁)))
  have hStepHex : IsPolyTime fun s => stepHasHexRaw (firstFrame (afterFrame (firstFrame s)))
      (afterFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.and (combine Bool.and (polyNatEq hr₁ hr₂) (polyNatSuccEq hc₁ hc₂))
        (polyCellBool hHs hr₁ hc₁))
      (combine Bool.and (combine Bool.and (polyNatEq hr₁ hr₂) (polyNatSuccEq hc₂ hc₁))
        (polyCellBool hHs hr₂ hc₂)))
      (combine Bool.and (combine Bool.and (polyNatEq hc₁ hc₂) (polyNatSuccEq hr₁ hr₂))
        (polyCellBool hVs hr₁ hc₁)))
      (combine Bool.and (combine Bool.and (polyNatEq hc₁ hc₂) (polyNatSuccEq hr₂ hr₁))
        (polyCellBool hVs hr₂ hc₂))
  have hStepOrLast : IsPolyTime fun s => stepOrLastRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (hE's.comp polyIsEmpty)
      (combine Bool.and (polyIsEndMark (polyMarkRaw hMs hEs)) (polyNotB hb))
      (combine Bool.and (combine Bool.and
        (polyNatSuccEq (hEs.comp hF) (hE's.comp hF)) hGridAdj)
        (combine (fun a b => a == b) hb hStepHex))
  have hDistPair : IsPolyTime fun s => distinctPairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNotB (combine Bool.and
        (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF))
        (polyNatEq (((hF.comp hA).comp hA).comp hF) (((hA.comp hA).comp hA).comp hF))))
  have hDistRow : IsPolyTime fun s => allF distinctPairRaw (afterFrame s) (firstFrame s) :=
    polyAllF hDistPair hA hF
  have hBoolMarked : IsPolyTime boolMarked := polyBlocks _ _ _
  have hEntryMarked : IsPolyTime entryMarked := polyBlocks _ _ _
  have hUnframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hE0 := hW.comp hF
  have hP : IsPolyTime fun s => pathRaw (X s) (W s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      ((hE0.comp hF).comp polyIsEmpty)
      (polyIsStartMark (polyMarkRaw hM hE0)))
      (polyAll2 hStepOrLast hX hW (polyAppend (hW.comp hA) (polyConst [false]))))
      (polyAllF hDistRow hW hW))
      (polySameLen (hW.comp hEntryMarked)
        (polyAppend ((hH.comp hUnframe).comp hBoolMarked) ((hV.comp hUnframe).comp hBoolMarked)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hwfD hwfS) hwfI) hB)
    hP

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable WitnessEdgeHexagonsInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** On any encoding `x` of a well-formed instance, the certificate
of a simple path has at most `21 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : WitnessEdgeHexagonsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {s t : Vertex i}
    {p : (gridGraph i).Walk s t} (hp : p.IsPath) :
    (bitEncode (certificateOf i p)).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨M, H, V⟩ := i
  obtain ⟨Mp, r, rfl, hMp, -⟩ := decoded_pair_parts hx
  have hMsum : (M.map List.length).sum ≤ Mp.length :=
    sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hMp
  have hR : 2 ≤ rows (M, H, V) := hw.1
  have hC : 2 ≤ cols (M, H, V) := hw.2.1
  have hMrows : ∀ row ∈ M, row.length = (M.headD []).length := fun row hr => (hw.2.2.1 row hr).1
  have hsum_eq : (M.map List.length).sum = M.length * (M.headD []).length := by
    have : M.map List.length = List.replicate M.length (M.headD []).length :=
      List.eq_replicate_iff.mpr ⟨by simp, fun n hn => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hn
        exact hMrows row hrow⟩
    rw [this, List.sum_replicate, smul_eq_mul]
  have hRC_le : rows (M, H, V) * cols (M, H, V) ≤ Mp.length := by
    simpa [rows, cols, hsum_eq] using hMsum
  have hcard_sup : p.support.length ≤ rows (M, H, V) * cols (M, H, V) := by
    have hnd := hp.support_nodup
    have hle : p.support.length ≤ Fintype.card (Vertex (M, H, V)) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    simpa [Vertex, Fintype.card_prod, Fintype.card_fin] using hle
  set N := (delimit Mp ++ r).length with hN
  have hMpN : Mp.length ≤ N := by
    simp only [hN, List.length_append, length_delimit]; omega
  have hsupN : p.support.length ≤ N := hcard_sup.trans (hRC_le.trans hMpN)
  have hRN : rows (M, H, V) ≤ N := by nlinarith
  have hCN : cols (M, H, V) ≤ N := by nlinarith
  have hpow : N < 2 ^ N := Nat.lt_two_pow_self
  have hent : ∀ e ∈ certificateOf (M, H, V) p, (bitEncode e).length ≤ 6 * N + 4 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj' : j < p.support.length := by simpa [certificateOf] using hj
    have heq : (certificateOf (M, H, V) p)[j]'hj =
        (j, (p.support[j]'hj').1.1, (p.support[j]'hj').2.1,
          if hj'' : j + 1 < p.support.length then
            stepHasHex H V (p.support[j]'hj').1 (p.support[j]'hj').2
              (p.support[j + 1]'hj'').1 (p.support[j + 1]'hj'').2
          else false) := by simp only [certificateOf, List.getElem_ofFn]
    rw [heq]
    set b : Bool := if hj'' : j + 1 < p.support.length then
      stepHasHex H V (p.support[j]'hj').1 (p.support[j]'hj').2
        (p.support[j + 1]'hj'').1 (p.support[j + 1]'hj'').2 else false
    change (delimit (encodeNat j) ++ (delimit (encodeNat (p.support[j]'hj').1.1) ++
      (delimit (encodeNat (p.support[j]'hj').2.1) ++ [b]))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
      List.length_singleton]
    have hs1 : j.size ≤ N := Nat.size_le.mpr (lt_of_lt_of_le (by omega) hpow.le)
    have hs2 : ((p.support[j]'hj').1 : ℕ).size ≤ N :=
      Nat.size_le.mpr (lt_of_lt_of_le (lt_of_lt_of_le (p.support[j]'hj').1.isLt hRN) hpow.le)
    have hs3 : ((p.support[j]'hj').2 : ℕ).size ≤ N :=
      Nat.size_le.mpr (lt_of_lt_of_le (lt_of_lt_of_le (p.support[j]'hj').2.isLt hCN) hpow.le)
    omega
  have hlen := length_bitEncode_list_le (certificateOf (M, H, V) p) (6 * N + 4) hent
  have hPlen : (certificateOf (M, H, V) p).length ≤ N := by
    simpa [certificateOf] using hsupN
  have h1 : (certificateOf (M, H, V) p).length * (2 * (6 * N + 4) + 1) ≤
      N * (12 * N + 9) := Nat.mul_le_mul hPlen (by omega)
  nlinarith

/-- **WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem witnessEdgeHexagons_mem_NP :
    witnessEdgeHexagonsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := WitnessEdgeHexagonsInstance) x with
  | none =>
    simp [witnessEdgeHexagonsDec, hx, verify]
  | some i =>
    simp only [witnessEdgeHexagonsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, t, hs, ht, p, hp, hcover⟩
      refine ⟨bitEncode (certificateOf i p), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hp
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _),
          check_complete hw hs ht hp hcover]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hP] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons
