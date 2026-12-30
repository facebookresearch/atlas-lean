/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.Sublists
public import MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted
import Mathlib.Data.Finset.Union

/-!
# Two-terminal graphs for regularizing a Hamiltonian cycle

The degree-four graph has six vertices. For degree five, join two copies of a graph
on twelve vertices. An independent set of size four in either copy must contain both
of its end vertices. The joining edge therefore allows at most one copy to score four.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

open Finset

/-- Number of vertices inserted per selected edge: six for degree four (`false`) and
twenty-four for degree five (`true`). -/
@[expose] public def width (d : Bool) : ℕ := if d then 24 else 6

/-- Independence number of the internal graph: two for degree four and seven for degree five. -/
@[expose] public def gain (d : Bool) : ℕ := if d then 7 else 2

/-- Internal edges with the two attachment edges and the retained original edge.
The old endpoints have local indices `w` and `w + 1`. -/
@[expose] public def framed (w : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (w, w + 1) :: (w, 0) :: (w + 1, w - 1) :: es

open MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted (cross)

/-- The edges share a label, or both endpoints of one edge lie strictly on the same side
of the line through the other. -/
@[expose] public def apart (p : ℕ → ℤ × ℤ) (e f : ℕ × ℕ) : Bool :=
  let a := p e.1
  let b := p e.2
  let c := p f.1
  let u := p f.2
  decide (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨
    0 < cross a b c * cross a b u ∨ 0 < cross c u a * cross c u b)

/-- No edge of the list has both ends in `s`. -/
@[expose] public def Free (es : List (ℕ × ℕ)) (s : Finset ℕ) : Prop :=
  ∀ e ∈ es, e.1 ∈ s → e.2 ∉ s

/-- Data for replacing a step of a Hamiltonian tour while keeping the old edge.
Internal labels run from `0` to `width d - 1`, in traversal order. -/
public structure Piece (d : Bool) where
  /-- Internal edges, oriented from smaller to larger labels. -/
  edges : List (ℕ × ℕ)
  /-- All internal endpoints are in range, and the pairs have no loops. -/
  bounds : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < width d
  /-- The internal labels occur consecutively on a spanning path. -/
  step : ∀ i, i + 1 < width d → (i, i + 1) ∈ edges
  /-- The ports each receive one extra neighbor outside the piece. -/
  regular : ∀ i, i < width d →
    ((range (width d)).filter fun j ↦ (i, j) ∈ edges ∨ (j, i) ∈ edges).card +
      (if i = 0 ∨ i + 1 = width d then 1 else 0) = if d then 5 else 4
  /-- No internal independent set exceeds the gain. -/
  upper : ∀ s ⊆ range (width d), Free edges s → s.card ≤ gain d
  /-- Either port can be avoided without losing a vertex. -/
  attain : ∀ left : Bool, ∃ s ⊆ range (width d), Free edges s ∧ s.card = gain d ∧
    (if left then 0 else width d - 1) ∉ s
  /-- Coordinates of both old endpoints and all new vertices. -/
  point : ℕ → ℤ × ℤ
  /-- Horizontal length of the base edge. -/
  scale : ℤ
  /-- The base has positive length. -/
  pos : 0 < scale
  /-- Local left endpoint. -/
  start : point (width d) = (0, 0)
  /-- Local right endpoint. -/
  finish : point (width d + 1) = (scale, 0)
  /-- New vertices project to the open base edge. -/
  inside : ∀ i, i < width d → 0 < (point i).1 ∧ (point i).1 < scale
  /-- All pairs of edges, including the base and the connectors, pass the line test. -/
  separate : ∀ e ∈ framed (width d) edges, ∀ f ∈ framed (width d) edges, apart point e f = true

private def e4 : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]

private def e5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 7), (1, 8), (1, 11), (2, 3), (2, 6),
    (2, 7), (3, 4), (3, 5), (3, 6), (4, 5), (4, 10), (4, 11), (5, 6), (5, 9), (5, 10),
    (6, 7), (6, 9), (7, 8), (7, 9), (8, 9), (8, 10), (8, 11), (9, 10), (10, 11)]

private def pair5 := (11, 12) :: e5 ++ e5.map fun e ↦ (12 + e.1, 12 + e.2)

private def p4 (i : ℕ) : ℤ × ℤ :=
  [(10, 40), (15, 50), (16, 44), (14, 44), (15, 42), (20, 40), (0, 0), (40, 0)].getD i (0, 0)

private def p5 (i : ℕ) : ℤ × ℤ :=
  let ps : List (ℤ × ℤ) :=
    [(0, 0), (33000, 66000), (24004, 27999), (24004, 15997), (32995, 9995), (33000, 17998),
      (29999, 24002), (33005, 33996), (42003, 27999), (36001, 23996), (41996, 16000), (66000, 0)]
  let copy (x : ℤ) := ps.map fun a ↦ (x + a.1, 264000 + a.2)
  (copy 33000 ++ copy 165000 ++ [(0, 0), (264000, 0)]).getD i (0, 0)

private def check (n : ℕ) (es : List (ℕ × ℕ)) (base : ℕ) (bonus : Bool) : Bool :=
  (List.range n).sublists.all fun xs ↦
    !(es.all fun e ↦ !(xs.contains e.1 && xs.contains e.2)) ||
      decide (xs.length ≤ base + (if bonus && xs.contains 0 && xs.contains (n - 1) then 1 else 0))

private theorem check_bound {n b : ℕ} {es : List (ℕ × ℕ)} {bonus : Bool}
    (h : check n es b bonus = true) {s : Finset ℕ} (hs : s ⊆ range n) (hf : Free es s) :
    s.card ≤ b + (if bonus = true ∧ 0 ∈ s ∧ n - 1 ∈ s then 1 else 0) := by
  let xs := (List.range n).filter fun i ↦ i ∈ s
  have mem (i : ℕ) : i ∈ xs ↔ i ∈ s := by
    simp only [xs, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hi ↦ List.mem_range.mpr (mem_range.mp (hs hi))
  have card : xs.length = s.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext i
    exact List.mem_toFinset.trans (mem i)
  have hall : (es.all fun e ↦ !(xs.contains e.1 && xs.contains e.2)) = true := by
    simpa [List.all_eq_true, mem, Free, imp_iff_not_or] using hf
  have l := List.all_eq_true.mp h xs (List.mem_sublists.mpr List.filter_sublist)
  rw [hall] at l
  simpa [card, mem, and_assoc] using l

private theorem bound4 (s : Finset ℕ) (hs : s ⊆ range (width false)) (hf : Free e4 s) :
    s.card ≤ gain false := by
  have h : check 6 e4 2 false = true := by decide +kernel
  simpa [gain] using check_bound h hs hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the 4096 sublists of one copy rather than the subsets of both copies.
private theorem check5 : check 12 e5 3 true = true := by decide +kernel

private theorem bound5 (s : Finset ℕ) (hs : s ⊆ range (width true)) (hf : Free pair5 s) :
    s.card ≤ gain true := by
  let l := (range 12).filter fun i ↦ i ∈ s
  let r := (range 12).filter fun i ↦ 12 + i ∈ s
  have hl : Free e5 l := by
    intro e he ha hb
    exact hf e (by simp [pair5, he]) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hr : Free e5 r := by
    intro e he ha hb
    exact hf (12 + e.1, 12 + e.2) (by
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hb := check_bound (s := l) check5 (filter_subset _ _) hl
  have hc := check_bound (s := r) check5 (filter_subset _ _) hr
  have hj := hf (11, 12) (by decide)
  have cover : s ⊆ l ∪ r.image (12 + ·) := by
    intro i hi
    have h : i < 24 := mem_range.mp (hs hi)
    by_cases h' : i < 12
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h', hi⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨i - 12, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩)
      · omega
      · rwa [Nat.add_sub_of_le (by omega : 12 ≤ i)]
      · omega
  have hu := (card_le_card cover).trans (card_union_le _ _)
  have hi : (r.image (12 + ·)).card ≤ r.card := card_image_le
  have hnot : 11 ∈ l → 0 ∉ r := fun h k ↦ hj (mem_filter.mp h).2 (mem_filter.mp k).2
  change s.card ≤ 7
  simp only [Nat.reduceSub] at hb hc
  split_ifs at hb hc with h k
  · exact (hnot h.2.2 k.2.1).elim
  all_goals omega

private def good (d : Bool) (es : List (ℕ × ℕ)) (p : ℕ → ℤ × ℤ) (D : ℤ) : Bool :=
  let n := width d
  let all := framed n es
  (es.all fun e ↦ decide (e.1 < e.2 ∧ e.2 < n)) &&
    ((List.range (n - 1)).all fun i ↦ es.contains (i, i + 1)) &&
    ((List.range n).all fun i ↦ decide (0 < (p i).1 ∧ (p i).1 < D)) &&
    (all.all fun e ↦ all.all fun f ↦ apart p e f)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The line test covers every pair among the 62 edges, including the base and connectors.
private theorem good5 : good true pair5 p5 264000 = true := by decide +kernel

private theorem good4 : good false e4 p4 40 = true := by decide +kernel

private theorem mkPiece {d : Bool} {es : List (ℕ × ℕ)} {p : ℕ → ℤ × ℤ} {D : ℤ}
    (h : good d es p D = true) (pos : 0 < D) (start : p (width d) = (0, 0))
    (finish : p (width d + 1) = (D, 0))
    (reg : ∀ i : Fin (width d),
      ((range (width d)).filter fun j ↦ (i.val, j) ∈ es ∨ (j, i.val) ∈ es).card +
        (if i.val = 0 ∨ i.val + 1 = width d then 1 else 0) = if d then 5 else 4)
    (upper : ∀ s ⊆ range (width d), Free es s → s.card ≤ gain d)
    (attain : ∀ left : Bool, ∃ s ⊆ range (width d), Free es s ∧ s.card = gain d ∧
      (if left then 0 else width d - 1) ∉ s) : Nonempty (Piece d) := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hb, hs⟩, hi⟩, ha⟩ := h
  exact ⟨⟨es, hb, fun i h ↦ hs i (by omega), fun i h ↦ reg ⟨i, h⟩, upper, attain,
    p, D, pos, start, finish, hi, ha⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- Each neighbor count scans the full two-copy edge table in both orientations.
/-- A two-terminal piece exists for either target degree. The degree-five construction
uses the high-scoring set in the copy opposite the port that is to be avoided. -/
public theorem piece_exists (d : Bool) : Nonempty (Piece d) := by
  cases d
  · apply mkPiece good4 (by decide) rfl rfl (by decide +kernel) bound4
    intro left
    refine ⟨{1, 4}, ?_⟩
    cases left <;> unfold Free <;> decide +kernel
  · apply mkPiece good5 (by decide) rfl rfl (by decide +kernel) bound5
    rintro (_ | _)
    · refine ⟨{0, 5, 7, 11, 13, 15, 22}, ?_⟩
      unfold Free
      decide +kernel
    · refine ⟨{1, 3, 10, 12, 17, 19, 23}, ?_⟩
      unfold Free
      decide +kernel

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
