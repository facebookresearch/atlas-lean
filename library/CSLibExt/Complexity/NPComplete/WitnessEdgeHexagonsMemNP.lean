/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WitnessEdgeHexagonsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Prod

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

* `check_sound`: if `check i P` passes, `i` is well formed and feasible. The path described by
  `P` is simple, so its edges are distinct. The count of flagged steps therefore shows that the
  path covers every hexagon edge.
* `check_complete`: for a well-formed instance `i`, a simple path `p` from a start circle to an
  end cap covering every hexagon edge gives a certificate `certificateOf i p` that passes `check`.
  If the canonical encoding of `i` has `N` bits, this witness takes at most `N (12 N + 9)` bits
  (`length_certificateOf_le`).
* `polyCheck` proves that `check` is polynomial-time on canonically encoded pairs of instances and
  certificates. `mem_NP_of_polyRaw` handles decoding and canonicalization of both inputs in the
  proof of `witnessEdgeHexagons_mem_NP`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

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

/-! ### Polynomial time and the length of the witness from a path -/

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : WitnessEdgeHexagonsInstance × Certificate => check z.1 z.2) := by
  simp only [check, wfDims, wfShape, wfInterior, boundsOk, pathOk, stepOk, gridAdj, stepHasHex,
    lastOk, isStartMark, isEndMark, mark, rows, cols, List.dropLast_eq_take, ← List.drop_one,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD,
    List.count_eq_length_filter, Bool.beq_eq_decide_eq, Bool.decide_eq_true]
  fun_prop

open PolyTimeKit in
/-- For a simple path in the grid of a well-formed instance with canonical encoding of length
`N`, `certificateOf` produces a list whose encoding has at most `N (12 N + 9)` bits. -/
private theorem length_certificateOf_le {i : WitnessEdgeHexagonsInstance} (hw : WellFormed i)
    {s t : Vertex i} {p : (gridGraph i).Walk s t} (hp : p.IsPath) :
    (bitEncode (certificateOf i p)).length ≤
      (bitEncode i).length * (12 * (bitEncode i).length + 9) := by
  set N := (bitEncode i).length with hN
  have hRC : rows i * cols i ≤ N := by
    have hm : i.1.map List.length = i.1.map (fun _ => cols i) :=
      List.map_congr_left fun row hrow => (hw.2.2.1 row hrow).1
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode i.1)
    rw [hm, List.map_const', List.sum_replicate, smul_eq_mul] at h
    exact h.trans (by rw [hN, length_bitEncode_prod]; omega)
  have hR := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_two.trans_le hw.2.1)).trans hRC
  have hC := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_two.trans_le hw.1)).trans hRC
  have hsup : p.support.length ≤ N := by
    refine le_trans ?_ hRC
    simpa [Vertex] using hp.support_nodup.length_le_card
  have hent : ∀ e ∈ certificateOf i p, (bitEncode e).length ≤ 6 * N + 4 := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
    set v := p.support[j.val]
    have hj := (size_le_self j.val).trans (j.isLt.le.trans hsup)
    have hr := (size_le_self v.1.val).trans (v.1.isLt.le.trans hR)
    have hc := (size_le_self v.2.val).trans (v.2.isLt.le.trans hC)
    omega
  exact (PolyTimeKit.length_bitEncode_list_le hent).trans
    (Nat.mul_le_mul (by simpa [certificateOf] using hsup) (by omega))

/-- **WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem witnessEdgeHexagons_mem_NP :
    witnessEdgeHexagonsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod hc hc))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod hd hd))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
    (P := fun i => WellFormed i ∧ WitnessEdgeHexagonsFeasible i) ?_ polyCheck
    (fun _ _ h => check_sound h)
    (Polynomial.X * (Polynomial.C 12 * Polynomial.X + Polynomial.C 9)) ?_
  · intro x
    cases hx : bitDecode (α := WitnessEdgeHexagonsInstance) x <;>
      simp [witnessEdgeHexagonsDec, hx]
  · rintro i ⟨hw, s, t, hs, ht, p, hp, hcover⟩
    refine ⟨certificateOf i p, check_complete hw hs ht hp hcover, ?_⟩
    simpa using length_certificateOf_le hw hp

end MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons
