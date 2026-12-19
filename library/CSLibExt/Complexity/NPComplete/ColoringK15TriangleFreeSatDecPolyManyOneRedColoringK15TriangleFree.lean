/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
import Mathlib.Data.List.Enum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs

`satDec_polyManyOneRed_coloringK15TriangleFree`: SAT reduces in polynomial time to GRAPH
K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs.

The reduction composes SAT ≤ 3-COLOR with a polynomial-time graph transformation and always
outputs `K = 3`. Every vertex becomes a chain of copies of a sixteen-vertex triangle-free gadget,
one copy per edge of the input graph, whose three terminals receive equal colors in every
3-coloring, and every color extends to a 3-coloring of the gadget. One terminal of each copy is
reserved for the corresponding edge, so the output graph is triangle-free with maximum degree
four, hence has no induced `K_{1,5}`.

Source:
F. Maffray and M. Preissmann, "On the NP-completeness of the k-colorability problem for
triangle-free graphs", Discrete Mathematics 162 (1996), 313-317,
doi:10.1016/S0012-365X(97)89267-9 (3-colorability is NP-complete for triangle-free graphs of
maximum degree 4);
P. A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity
of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
doi:10.1002/jgt.22028, Theorem 16 and Theorem 21(i).6 ("3-Colouring is NP-complete for
(C₃, K₁,ᵣ)-free graphs for all r ≥ 5");
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance (a simple graph
given by an edge list), `K` is positive, the graph has no triangle, and `K_{1,5}` is not an
induced subgraph of it. -/
def WellFormed (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ (GraphColoring.Graph i).CliqueFree 3 ∧
    ¬ (completeBipartiteGraph (Fin 1) (Fin 5)).IsIndContained (GraphColoring.Graph i)

open Classical in
/-- GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs as a decision problem over
bitstrings. -/
noncomputable def coloringK15TriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

section Helpers

private abbrev Pin := Fin 16
private abbrev Hue := Fin 3

private def links : List (Pin × Pin) :=
  [(0, 13), (0, 5), (1, 13), (1, 7), (2, 12), (2, 13), (2, 7), (3, 15), (3, 13),
   (3, 14), (3, 6), (4, 9), (4, 10), (4, 12), (5, 10), (5, 11), (5, 6), (6, 8),
   (6, 9), (7, 14), (7, 15), (8, 10), (8, 12), (8, 14), (9, 11), (9, 15), (10, 15),
   (11, 12), (11, 14)]

private def paint : Pin → Hue :=
  ![2, 2, 2, 0, 2, 0, 1, 0, 0, 0, 1, 2, 1, 1, 1, 2]

set_option maxRecDepth 4096 in
private lemma extend (a : Hue) :
    ∃ c : Pin → Hue, c 0 = a ∧ c 1 = a ∧ c 2 = a ∧ ∀ e ∈ links, c e.1 ≠ c e.2 := by
  refine ⟨Equiv.swap 2 a ∘ paint, ?_, ?_, ?_, ?_⟩
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_left _ _
  · intro e he
    exact (Equiv.swap 2 a).injective.ne
      ((by decide +kernel : ∀ p ∈ links, paint p.1 ≠ paint p.2) e he)

private def checkColors (used : List Hue) (p : Hue → Bool) : Bool :=
  [0, 1, 2].all fun a => if a ∈ used then true else p a

private lemma checked {used : List Hue} {p : Hue → Bool} (h : checkColors used p = true)
    (a : Hue) (ha : a ∉ used) : p a = true := by
  simpa [ha] using List.all_eq_true.mp h a ((by decide : ∀ b : Hue, b ∈ [0, 1, 2]) a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- The search considers all legal partial colorings of the sixteen pins.
private lemma rigid (c : Pin → Hue) (h : ∀ e ∈ links, c e.1 ≠ c e.2) :
    c 0 = c 1 ∧ c 0 = c 2 := by
  have key : (
      checkColors [] fun x3 =>
      checkColors [x3] fun x6 =>
      checkColors [x6] fun x5 =>
      checkColors [x6] fun x8 =>
      checkColors [x5, x8] fun x10 =>
      checkColors [x3, x8] fun x14 =>
      checkColors [x5, x14] fun x11 =>
      checkColors [x6, x11] fun x9 =>
      checkColors [x3, x9, x10] fun x15 =>
      checkColors [x14, x15] fun x7 =>
      checkColors [x8, x11] fun x12 =>
      checkColors [x9, x10, x12] fun x4 =>
      checkColors [x12, x7] fun x2 =>
      checkColors [x2, x3] fun x13 =>
      checkColors [x13, x5] fun x0 =>
      checkColors [x13, x7] fun x1 =>
      x0 == x1 && x0 == x2) = true := by decide +kernel
  replace key := checked key (c 3) (by
    simp)
  replace key := checked key (c 6) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (h (3, 6) (by decide)).symm)
  replace key := checked key (c 5) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (h (5, 6) (by decide)))
  replace key := checked key (c 8) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (h (6, 8) (by decide)).symm)
  replace key := checked key (c 10) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (5, 10) (by decide)).symm, (h (8, 10) (by decide)).symm⟩)
  replace key := checked key (c 14) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (3, 14) (by decide)).symm, (h (8, 14) (by decide)).symm⟩)
  replace key := checked key (c 11) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (5, 11) (by decide)).symm, (h (11, 14) (by decide))⟩)
  replace key := checked key (c 9) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (6, 9) (by decide)).symm, (h (9, 11) (by decide))⟩)
  replace key := checked key (c 15) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (3, 15) (by decide)).symm, (h (9, 15) (by decide)).symm,
      (h (10, 15) (by decide)).symm⟩)
  replace key := checked key (c 7) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (7, 14) (by decide)), (h (7, 15) (by decide))⟩)
  replace key := checked key (c 12) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (8, 12) (by decide)).symm, (h (11, 12) (by decide)).symm⟩)
  replace key := checked key (c 4) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (4, 9) (by decide)), (h (4, 10) (by decide)), (h (4, 12) (by decide))⟩)
  replace key := checked key (c 2) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (2, 12) (by decide)), (h (2, 7) (by decide))⟩)
  replace key := checked key (c 13) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (2, 13) (by decide)).symm, (h (3, 13) (by decide)).symm⟩)
  replace key := checked key (c 0) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (0, 13) (by decide)), (h (0, 5) (by decide))⟩)
  replace key := checked key (c 1) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(h (1, 13) (by decide)), (h (1, 7) (by decide))⟩)
  simpa using key

private abbrev V := ℕ × ℕ × Pin
private abbrev Edge := ℕ × ℕ

private def slot (v t : ℕ) (k : Pin) : V :=
  if k = 1 then (v, t + 1, 0) else (v, t, k)

private lemma slot_inj (v t : ℕ) : Function.Injective (slot v t) := by
  intro i j h
  unfold slot at h
  split_ifs at h <;> simp_all

private def cell (v t : ℕ) := links.map (Prod.map (slot v t) (slot v t))

private def row (n : ℕ) (a : Edge × ℕ) : List (V × V) :=
  ((a.1.1, a.2, 2), (a.1.2, a.2, 2)) ::
    (List.range n).flatMap fun v => cell v a.2

private def board (n : ℕ) (es : List Edge) := es.zipIdx.flatMap (row n)

private lemma link_info : ∀ e ∈ links, e.1 < e.2 ∧ 2 < e.2 := by decide +kernel

private lemma cell_info {v t : ℕ} {e : V × V} (h : e ∈ cell v t) :
    e.2.1 = v ∧ e.2.2.1 = t ∧ 2 < e.2.2.2 ∧ e.1.2.2 < e.2.2.2 := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp h
  have hh : i < j ∧ 2 < j := link_info _ hij
  have hj : j ≠ 1 := ne_of_gt (lt_trans (by decide : (1 : Pin) < 2) hh.2)
  simp only [Prod.map_apply, slot, hj, ↓reduceIte]
  split
  · exact ⟨trivial, trivial, hh.2, lt_trans (by decide : (0 : Pin) < 2) hh.2⟩
  · exact ⟨trivial, trivial, hh.2, hh.1⟩

private lemma row_time {n : ℕ} {a : Edge × ℕ} {e : V × V} (h : e ∈ row n a) :
    e.2.2.1 = a.2 := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  obtain ⟨_, _, he⟩ := List.mem_flatMap.mp h
  exact (cell_info he).2.1

private lemma row_nodup (n : ℕ) (a : Edge × ℕ) : (row n a).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨_, _, he⟩ := List.mem_flatMap.mp h
    exact (lt_irrefl (2 : Pin)) (cell_info he).2.2.1
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    exact (by decide +kernel : links.Nodup).map
      (Function.Injective.prodMap (slot_inj v a.2) (slot_inj v a.2))
  · apply List.Pairwise.imp _ (List.nodup_range (n := n))
    intro v w h e ha hb
    exact h ((cell_info ha).1.symm.trans (cell_info hb).1)

private lemma board_nodup (n : ℕ) (es : List Edge) : (board n es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => row_nodup n a, ?_⟩
  have h := List.nodup_zipIdx_map_snd es
  rw [List.Nodup, List.pairwise_map] at h
  exact h.imp fun {_ _} hne {_} ha hb => hne ((row_time ha).symm.trans (row_time hb))

private def Good (n : ℕ) (es : List Edge) :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private lemma in_board {n : ℕ} {es : List Edge} {e : V × V} :
    e ∈ board n es ↔ ∃ t, ∃ h : t < es.length,
      e = ((es[t].1, t, 2), (es[t].2, t, 2)) ∨ ∃ v < n, e ∈ cell v t := by
  simp only [board, List.mem_flatMap, List.exists_mem_zipIdx', row, List.mem_cons,
    List.mem_range]

private lemma coloring {n : ℕ} {es : List Edge} (hg : Good n es) :
    (∃ C : V → Hue, ∀ e ∈ board n es, C e.1 ≠ C e.2) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨C, hc⟩
    refine ⟨fun v => C (v, 0, 0), ?_⟩
    have step (v t : ℕ) (hv : v < n) (ht : t < es.length) :=
      rigid (C ∘ slot v t) fun p hp => hc _ (in_board.mpr
        ⟨t, ht, .inr ⟨v, hv, List.mem_map.mpr ⟨p, hp, rfl⟩⟩⟩)
    have eq (v t : ℕ) (hv : v < n) (ht : t ≤ es.length) : C (v, 0, 0) = C (v, t, 0) := by
      induction t with
      | zero => rfl
      | succ t ih => exact (ih (by omega)).trans (step v t hv ht).1
    have out (v t : ℕ) (hv : v < n) (ht : t < es.length) : C (v, 0, 0) = C (v, t, 2) :=
      (eq v t hv ht.le).trans (step v t hv ht).2
    rw [ColProper, List.forall_mem_iff_getElem]
    intro t ht
    obtain ⟨ha, hb, _⟩ := hg _ (List.getElem_mem ht)
    rw [out _ t ha ht, out _ t hb ht]
    exact hc _ (in_board.mpr ⟨t, ht, .inl rfl⟩)
  · rintro ⟨c, hc⟩
    choose f hf using extend
    refine ⟨fun x => f (c x.1) x.2.2, fun e he => ?_⟩
    obtain ⟨t, ht, rfl | ⟨v, _, hv⟩⟩ := in_board.mp he
    · simp only [(hf _).2.2.1]
      exact hc _ (List.getElem_mem ht)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have hs (k : Pin) : f (c (slot v t k).1) (slot v t k).2.2 = f (c v) k := by
      by_cases h : k = 1
      · subst k
        exact (hf _).1.trans (hf _).2.1.symm
      · simp [slot, h]
    change f (c (slot v t p.1).1) (slot v t p.1).2.2 ≠ f (c (slot v t p.2).1) (slot v t p.2).2.2
    rw [hs, hs]
    exact (hf _).2.2.2 p hp

-- A flag marks neighbors reached through the identification of pins 1 and 0.
private def near : Pin → List (Bool × Pin) :=
  ![[(false, 13), (false, 5), (true, 13), (true, 7)],
    [],
    [(false, 12), (false, 13), (false, 7)],
    [(false, 15), (false, 13), (false, 14), (false, 6)],
    [(false, 9), (false, 10), (false, 12)],
    [(false, 0), (false, 10), (false, 11), (false, 6)],
    [(false, 3), (false, 5), (false, 8), (false, 9)],
    [(true, 0), (false, 2), (false, 14), (false, 15)],
    [(false, 6), (false, 10), (false, 12), (false, 14)],
    [(false, 4), (false, 6), (false, 11), (false, 15)],
    [(false, 4), (false, 5), (false, 8), (false, 15)],
    [(false, 5), (false, 9), (false, 12), (false, 14)],
    [(false, 2), (false, 4), (false, 8), (false, 11)],
    [(false, 0), (true, 0), (false, 2), (false, 3)],
    [(false, 3), (false, 7), (false, 8), (false, 11)],
    [(false, 3), (false, 7), (false, 9), (false, 10)]]

private def walk (x : V) (d : Bool × Pin) : V :=
  (x.1, if d.1 then (if x.2.2 = 0 then x.2.1 - 1 else x.2.1 + 1) else x.2.1, d.2)

private def mate (es : List Edge) (x : V) : V :=
  let e := es[x.2.1]?.getD (0, 0)
  (if x.1 = e.1 then e.2 else e.1, x.2.1, 2)

private def LocalEdge (x y : V) := y ∈ (near x.2.2).map (walk x)

private lemma local_links {v t : ℕ} {x y : V} (h : (x, y) ∈ cell v t) :
    LocalEdge x y ∧ LocalEdge y x := by
  obtain ⟨⟨i, j⟩, hij, he⟩ := List.mem_map.mp h
  cases he
  have aux : ∀ p ∈ links, p.2 ≠ 1 ∧ p.2 ≠ 0 ∧
      (if p.1 = 1 then (true, p.2) ∈ near 0 ∧ (true, 0) ∈ near p.2
        else (false, p.2) ∈ near p.1 ∧ (false, p.1) ∈ near p.2) := by decide +kernel
  obtain ⟨hj, hz, hh⟩ := aux (i, j) hij
  change j ≠ 1 at hj
  change j ≠ 0 at hz
  by_cases hi : i = 1
  · simp only [hi, ↓reduceIte] at hh
    exact ⟨List.mem_map.mpr ⟨(true, j), by simpa [slot, hi] using hh.1,
        by simp [slot, hi, hj, walk]⟩,
      List.mem_map.mpr ⟨(true, 0), by simpa [slot, hj] using hh.2,
        by simp [slot, hi, hj, hz, walk]⟩⟩
  · simp only [hi, ↓reduceIte] at hh
    exact ⟨List.mem_map.mpr ⟨(false, j), by simpa [slot, hi] using hh.1,
        by simp [slot, hi, hj, walk]⟩,
      List.mem_map.mpr ⟨(false, i), by simpa [slot, hj] using hh.2,
        by simp [slot, hi, hj, walk]⟩⟩

private def Touch (es : List Edge) (x y : V) :=
  LocalEdge x y ∨ (x.2.2 = 2 ∧ y = mate es x ∧ x.1 ≠ y.1)

private lemma touch {n : ℕ} {es : List Edge} (hg : Good n es) {x y : V}
    (h : (x, y) ∈ board n es) : Touch es x y ∧ Touch es y x := by
  obtain ⟨t, ht, he | ⟨v, _, hv⟩⟩ := in_board.mp h
  · cases he
    have hn := (hg _ (List.getElem_mem ht)).2.2
    exact ⟨.inr ⟨rfl, by simp [mate, ht], hn⟩, .inr ⟨rfl, by simp [mate, ht, hn.symm], hn.symm⟩⟩
  · exact ⟨.inl (local_links hv).1, .inl (local_links hv).2⟩

private def neighbors (es : List Edge) (x : V) :=
  (near x.2.2).map (walk x) ++ if x.2.2 = 2 then [mate es x] else []

private lemma neighbors_le (es : List Edge) (x : V) : (neighbors es x).length ≤ 4 := by
  have key : ∀ i : Pin, (near i).length + (if i = 2 then 1 else 0) ≤ 4 := by decide +kernel
  simpa [neighbors, apply_ite List.length] using key x.2.2

private lemma touch_mem {es : List Edge} {x y : V} (h : Touch es x y) :
    y ∈ neighbors es x := by
  rcases h with h | ⟨h, rfl, _⟩
  · exact List.mem_append_left _ h
  · simp [neighbors, h]

private lemma local_info {x y : V} (h : LocalEdge x y) :
    x.1 = y.1 ∧ y.2.2 ∈ (near x.2.2).map Prod.snd := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

private lemma triangle {es : List Edge} {x y z : V} (a : Touch es x y)
    (b : Touch es x z) (c : Touch es y z) : False := by
  have key : ∀ i : Pin, ∀ j ∈ (near i).map Prod.snd, ∀ k ∈ (near i).map Prod.snd,
      k ∉ (near j).map Prod.snd := by decide +kernel
  have miss : (2 : Pin) ∉ (near 2).map Prod.snd := by decide
  rcases a with a | ⟨hx, rfl, hn⟩ <;> rcases b with b | ⟨hx', rfl, hn'⟩
  · rcases c with c | ⟨_, _, hn⟩
    · exact key _ _ (local_info a).2 _ (local_info b).2 (local_info c).2
    · exact hn ((local_info a).1.symm.trans (local_info b).1)
  · rcases c with c | ⟨hy, _, _⟩
    · exact hn' ((local_info a).1.trans (local_info c).1)
    · exact miss (by simpa [hy, hx'] using (local_info a).2)
  · rcases c with c | ⟨_, h, _⟩
    · exact hn ((local_info b).1.trans (local_info c).1.symm)
    · have hz : z.2.2 = 2 := by rw [h]; rfl
      exact miss (by simpa [hz, hx] using (local_info b).2)
  · rcases c with c | ⟨_, _, h⟩
    · exact miss (local_info c).2
    · exact h rfl

private abbrev Bits := List Bool

private def unary (n : ℕ) := List.replicate n true

private def positive : Bits → PosNum
  | [] => .one
  | b :: bs => if b then .bit1 (positive bs) else .bit0 (positive bs)

private def number (s : Bits) : ℕ := positive s

private lemma code_number (s : Bits) : bitEncode (number s) = s ++ [true] := by
  change Computability.encodeNum ((positive s : ℕ) : Num) = _
  rw [PosNum.of_to_nat]
  change Computability.encodePosNum (positive s) = _
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [positive, Computability.encodePosNum, ih]

private def label (x : V) :=
  number (delimit (unary x.1) ++ (delimit (unary x.2.1) ++ unary x.2.2.val))

private lemma label_inj : Function.Injective label := by
  rintro ⟨v, t, i⟩ ⟨w, u, j⟩ h
  have e := congrArg bitEncode h
  simp only [label, code_number, List.append_cancel_right_eq] at e
  have h₁ := congrArg undelimit e
  simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at h₁
  have h₂ := congrArg undelimit h₁.2
  simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at h₂
  have hu : Function.Injective unary := fun a b hab => by
    simpa [unary] using congrArg List.length hab
  exact Prod.ext (hu h₁.1) (Prod.ext (hu h₂.1) (Fin.ext (hu h₂.2)))

private def count (n m : ℕ) := number (unary (2 * n + 2 * m + 18))

private lemma small {n m : ℕ} {x : V} (hv : x.1 < n) (ht : x.2.1 ≤ m) :
    label x < count n m := by
  by_contra! h
  have hs := Nat.size_le_size h
  rw [← BinaryNatEncoding.length_bitEncode, ← BinaryNatEncoding.length_bitEncode] at hs
  simp only [count, label, code_number, unary, List.length_append, length_delimit,
    List.length_replicate] at hs
  have hi : x.2.2.val < 16 := x.2.2.isLt
  omega

private def output (n : ℕ) (es : List Edge) : GraphColoringInstance :=
  (count n es.length, (board n es).map (Prod.map label label), 3)

private lemma board_bounds {n : ℕ} {es : List Edge} (hg : Good n es) {x y : V}
    (h : (x, y) ∈ board n es) :
    label x < count n es.length ∧ label y < count n es.length := by
  obtain ⟨t, ht, he | ⟨v, hv, hc⟩⟩ := in_board.mp h
  · cases he
    obtain ⟨hu, hw, _⟩ := hg _ (List.getElem_mem ht)
    exact ⟨small hu ht.le, small hw ht.le⟩
  obtain ⟨⟨i, j⟩, _, he⟩ := List.mem_map.mp hc
  cases he
  have hs (k : Pin) : label (slot v t k) < count n es.length := by
    unfold slot
    split
    · exact small hv ht
    · exact small hv ht.le
  exact ⟨hs i, hs j⟩

private lemma asymmetric {n : ℕ} {es : List Edge} (hg : Good n es) {x y : V}
    (h : (x, y) ∈ board n es) (hr : (y, x) ∈ board n es) : False := by
  have aux {u w : V} (he : (u, w) ∈ board n es) :
      u.2.2 < w.2.2 ∨ ∃ t, ∃ ht : t < es.length,
        u = (es[t].1, t, 2) ∧ w = (es[t].2, t, 2) := by
    obtain ⟨t, ht, e | ⟨_, _, hc⟩⟩ := in_board.mp he
    · exact .inr ⟨t, ht, Prod.mk.inj e⟩
    · exact .inl (cell_info hc).2.2.2
  rcases aux h with h₁ | ⟨t, ht, rfl, rfl⟩ <;> rcases aux hr with h₂ | ⟨s, hs, h₃, h₄⟩
  · exact (lt_asymm h₁ h₂)
  · rw [h₃, h₄] at h₁
    exact lt_irrefl _ h₁
  · exact lt_irrefl _ h₂
  · obtain rfl : t = s := congrArg (fun x : V => x.2.1) h₃
    exact (hg _ (List.getElem_mem ht)).2.2 (congrArg Prod.fst h₄)

private lemma basic {n : ℕ} {es : List Edge} (hg : Good n es) :
    GraphColoring.WellFormed (output n es) := by
  have hi := Function.Injective.prodMap label_inj label_inj
  refine ⟨(board_nodup n es).map hi, fun e he => ?_⟩
  obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp he
  obtain ⟨hx, hy⟩ := board_bounds hg h
  refine ⟨hx, hy, label_inj.ne ?_, ?_⟩
  · rintro rfl
    exact asymmetric hg h h
  · intro hr
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hr
    have : p = (y, x) := hi heq
    subst p
    exact asymmetric hg h hp

private noncomputable def readV := Function.invFun label

private lemma read_label (x : V) : readV (label x) = x :=
  Function.leftInverse_invFun label_inj x

private lemma adj {n : ℕ} {es : List Edge} (hg : Good n es)
    {i j : Fin (output n es).1} (h : (Graph (output n es)).Adj i j) :
    Touch es (readV i.val) (readV j.val) ∧ label (readV j.val) = j.val := by
  obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · obtain ⟨⟨x, y⟩, hp, e⟩ := List.mem_map.mp h
    obtain ⟨hx, hy⟩ := Prod.mk.inj (show (label x, label y) = (i.val, j.val) from e)
    rw [← hx, ← hy, read_label, read_label]
    exact ⟨(touch hg hp).1, rfl⟩
  · obtain ⟨⟨x, y⟩, hp, e⟩ := List.mem_map.mp h
    obtain ⟨hy, hx⟩ := Prod.mk.inj (show (label x, label y) = (j.val, i.val) from e)
    rw [← hx, ← hy, read_label, read_label]
    exact ⟨(touch hg hp).2, rfl⟩

private lemma valid {n : ℕ} {es : List Edge} (hg : Good n es) : WellFormed (output n es) := by
  refine ⟨basic hg, Nat.succ_pos 2, ?_, ?_⟩
  · by_contra h
    obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp h
    have edge (i j : Fin 3) (hne : i ≠ j) :=
      (adj hg (f.toHom.map_adj (show (SimpleGraph.completeGraph (Fin 3)).Adj i j from hne))).1
    exact triangle (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 1 2 (by decide))
  · rintro ⟨f⟩
    let g := fun i : Fin 5 => (f (Sum.inr i)).val
    have hi : Function.Injective g := fun _ _ h =>
      Sum.inr_injective (f.injective (Fin.ext h))
    let ns := (neighbors es (readV (f (Sum.inl 0)).val)).map label
    have sub : Finset.univ.image g ⊆ ns.toFinset := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have h := adj hg (f.map_rel_iff.mpr (show (completeBipartiteGraph (Fin 1) (Fin 5)).Adj
        (Sum.inl 0) (Sum.inr i) by simp))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, touch_mem h.1, h.2⟩)
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le ns)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at bound
    simp only [ns, List.length_map] at bound
    exact (by decide : ¬ 5 ≤ 4) (bound.trans (neighbors_le _ _))

private lemma correct {n : ℕ} {es : List Edge} (hg : Good n es) :
    Cslib.Complexity.Karp.col3Dec (encodeE n es) =
      coloringK15TriangleFreeDec (bitEncode (output n es)) := by
  have hb : Good (output n es).1 (output n es).2.1 :=
    fun p hp => ((basic hg).2 p hp).imp_right fun h => h.imp_right And.left
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from
    fun e he => ⟨(hg _ he).1, (hg _ he).2.1⟩), colorable_iff_exists_colProper hg, ← coloring hg]
  simp only [coloringK15TriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    valid hg, true_and]
  change _ ↔ (edgeGraph _ _).Colorable 3
  rw [colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ readV, fun e he => ?_⟩
    obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp he
    simpa only [Function.comp_apply, Prod.map_apply, read_label] using hc (x, y) h
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ label, fun p hp => hc _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Iteration
open MetaMathlibExt.TM2Composition (X glue update_nil_eq_initList eval_mono)
open Turing Function

-- Use the iteration machine with an explicit bound on every intermediate tape.
private lemma repeat_poly {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ x : Bits, ∀ i ≤ (bitEncode x).length + 1,
      (bitEncode (f^[i] x)).length ≤ p.eval (bitEncode x).length) :
    IsPolyTime (fun x : Bits => f^[(bitEncode x).length + 1] x) := by
  obtain ⟨h⟩ := hf
  let translate := glue h h
  let time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp p + Polynomial.C 4 * p + Polynomial.C 3)
  refine ⟨{
    tm := iterTM h.tm translate, inputAlphabet := h.inputAlphabet,
    outputAlphabet := h.outputAlphabet, time := time, outputsFun := ?_ }⟩
  intro x
  apply Classical.choice
  let xs := inp h x
  let n := (bitEncode x).length
  have len : xs.length = n := by simp [xs, inp, n, bitEncode]
  have countRun := cnt_loop translate xs h.tm.initialState none (initList h.tm xs).stk
    [] [] (initList_stk_self xs)
  rw [update_initList_stk] at countRun
  have restore := rst_loop translate (xs.reverse ++ []) h.tm.initialState none (fun _ => [])
    (xs.reverse ++ [])
  have rebuilt : (xs.reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      xs := by simp
  rw [rebuilt, update_nil_eq_initList] at restore
  obtain ⟨k, hk, run⟩ := run_loop h (p.eval n) n x (xs.reverse ++ [])
    (by simp [len]) (hp x)
  refine ⟨⟨⟨k + (2 * (xs.reverse ++ []).length + 1) + (2 * xs.length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm translate).step)^[_]
      (some (initList (iterTM h.tm translate) xs)) =
        some (haltList (iterTM h.tm translate) (out h (f^[n + 1] x)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm translate)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, countRun, restore, run]
    rfl
  · change _ ≤ time.eval n
    simp only [List.length_append, List.length_reverse, List.length_nil, len, time,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def pack (x y : Bits) := delimit x ++ y

@[simp] private lemma fst_pack (x y : Bits) : firstFrame (pack x y) = x :=
  firstFrame_delimit _ _

@[simp] private lemma snd_pack (x y : Bits) : afterFrame (pack x y) = y :=
  afterFrame_delimit _ _

private lemma polySelf : IsPolyTime (fun x : Bits => x) := by
  have h := polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) ()
  have e : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = fun x => x := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (b :: ·) ih
  rw [e] at h
  exact h

-- The cursor contains the unprocessed frames, a unary index, and a fixed parameter.
private def next (s : Bits) :=
  pack (afterFrame (firstFrame s))
    (pack (true :: firstFrame (afterFrame s)) (afterFrame (afterFrame s)))

private def tick (g : Bits → Bits) (s : Bits) :=
  let c := firstFrame s
  if (firstFrame c).isEmpty then s
  else pack (next c) (afterFrame s ++ g c)

private lemma polyTick {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime (tick g) := by
  have hn : IsPolyTime next := polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack (polyAppend (polyConst [true]) (polyAfterFrame.comp polyFirstFrame))
      (polyAfterFrame.comp polyAfterFrame))
  exact polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp hn) (polyAppend polyAfterFrame (polyFirstFrame.comp hg)))

private lemma next_le (s : Bits) : (next s).length ≤ s.length + 4 := by
  have := length_frames s
  have := length_afterFrame_le (firstFrame s)
  have := length_frames (afterFrame s)
  simp only [next, pack, List.length_append, length_delimit, List.length_cons]
  omega

private lemma tick_le (g : Bits → Bits) (s : Bits) :
    (firstFrame (tick g s)).length ≤ (firstFrame s).length + 4 ∧
    (tick g s).length ≤ s.length + 9 + (g (firstFrame s)).length := by
  simp only [tick]
  split
  · omega
  have := next_le (firstFrame s)
  have := length_frames s
  rw [fst_pack]
  simp only [pack, List.length_append, length_delimit]
  omega

private def runMany (g : Bits → Bits) (s : Bits) :=
  afterFrame ((tick g)^[(bitEncode s).length + 1] s)

private lemma polyRun {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime (runMany g) := by
  obtain ⟨q, hq⟩ := hg.length_bound
  let b := Polynomial.C 5 * Polynomial.X + Polynomial.C 4
  let p := Polynomial.C 3 * (Polynomial.X + (Polynomial.X + 1) *
    (Polynomial.C 9 + q.comp b))
  refine (repeat_poly (polyTick hg) p ?_).comp polyAfterFrame
  intro x i hi
  let n := (bitEncode x).length
  have hx : x.length ≤ n := by simp only [n, length_bitEncode_bits]; omega
  have aux (j : ℕ) (hj : j ≤ n + 1) :
      (firstFrame ((tick g)^[j] x)).length ≤ n + 4 * j ∧
      ((tick g)^[j] x).length ≤ n + j * (9 + q.eval (b.eval n)) := by
    induction j with
    | zero =>
      have := length_frames x
      simp only [iterate_zero_apply, mul_zero, zero_mul]
      omega
    | succ j ih =>
      obtain ⟨hc, hs⟩ := ih (by omega)
      have hb : (firstFrame ((tick g)^[j] x)).length ≤ b.eval n := by
        simp only [b, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      have hm := (hq _).trans (eval_mono q hb)
      obtain ⟨ht, hl⟩ := tick_le g ((tick g)^[j] x)
      rw [iterate_succ_apply', add_one_mul]
      omega
  change _ ≤ p.eval n
  rw [length_bitEncode_bits]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
  exact Nat.mul_le_mul_left _ ((aux i hi).2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hi) _))

private def frames {α : Type} (enc : α → Bits) (l : List α) :=
  l.flatMap fun a => delimit (enc a)

private def emitMany (body : Bits → Bits) (xs ctx : Bits) :=
  runMany (fun c => body (pack (firstFrame (firstFrame c)) (afterFrame c)))
    (pack (pack xs (pack [] ctx)) [])

private lemma polyMany {body xs ctx : Bits → Bits} (hb : IsPolyTime body)
    (hx : IsPolyTime xs) (hc : IsPolyTime ctx) :
    IsPolyTime (fun s => emitMany body (xs s) (ctx s)) :=
  (polyPack (polyPack hx (polyPack (polyConst []) hc)) (polyConst [])).comp
    (polyRun ((polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame).comp hb))

private lemma many_eq {α : Type} (enc : α → Bits) (l : List α) (body : Bits → Bits)
    (ctx : Bits) (f : α → ℕ → Bits)
    (h : ∀ a i, body (pack (enc a) (pack (unary i) ctx)) = f a i) :
    emitMany body (frames enc l) ctx = l.zipIdx.flatMap fun p => f p.1 p.2 := by
  let g := fun c => body (pack (firstFrame (firstFrame c)) (afterFrame c))
  let st := fun (as : List α) (i : ℕ) (r : Bits) =>
    pack (pack (frames enc as) (pack (unary i) ctx)) r
  have aux (as : List α) (i : ℕ) (r : Bits) (k : ℕ) (hk : as.length ≤ k) :
      afterFrame ((tick g)^[k] (st as i r)) =
        r ++ (as.zipIdx i).flatMap fun p => f p.1 p.2 := by
    induction as generalizing i r k with
    | nil =>
      have fix : tick g (st [] i r) = st [] i r := by simp [tick, st, frames]
      rw [iterate_fixed fix]
      simp [st]
    | cons a as ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have he : tick g (st (a :: as) i r) = st as (i + 1) (r ++ f a i) := by
          have hf : frames enc (a :: as) = pack (enc a) (frames enc as) := rfl
          have hn : unary (i + 1) = true :: unary i := List.replicate_succ
          have ne : (pack (enc a) (frames enc as)).isEmpty = false := by
            unfold pack
            cases enc a <;> rfl
          simp only [tick, g, st, hf, fst_pack, snd_pack, ne, Bool.false_eq_true,
            ↓reduceIte, next, hn, h]
        rw [iterate_succ_apply, he, ih _ _ _ (by simpa using hk)]
        simp [List.zipIdx_cons, List.append_assoc]
  have hl : l.length ≤ (frames enc l).length := by
    induction l with
    | nil => simp
    | cons a as ih =>
      change (a :: as).length ≤ (delimit (enc a) ++ frames enc as).length
      simp only [List.length_cons, List.length_append, length_delimit]
      omega
  have he := aux l 0 [] ((bitEncode (st l 0 [])).length + 1) (by
    simp only [length_bitEncode_bits, st, pack, List.length_append, length_delimit]
    omega)
  exact he

private lemma polyFlat {α : Type} (ps : List α) {g : α → Bits → Bits}
    (hg : ∀ p ∈ ps, IsPolyTime (g p)) : IsPolyTime (fun s => ps.flatMap fun p => g p s) := by
  induction ps with
  | nil => exact polyConst []
  | cons p ps ih =>
    exact polyAppend (hg p (by simp)) (ih fun q hq => hg q (by simp [hq]))

-- The code of pin `k` of the gadget copy of vertex `V` at time `T`.
private def pinCode (V T : Bits) (k : Pin) : Bits :=
  if k = 1 then delimit V ++ (delimit (true :: T) ++ [true])
  else delimit V ++ (delimit T ++ (unary k.val ++ [true]))

private lemma pin_code (v t : ℕ) (k : Pin) :
    bitEncode (label (slot v t k)) = pinCode (unary v) (unary t) k := by
  unfold slot pinCode
  split_ifs <;> rw [label, code_number] <;> simp [unary, List.replicate_succ]

private def edgeCode (a b : Bits) : Bits := delimit (delimit a ++ b)

private def cellBits (V T : Bits) : Bits :=
  links.flatMap fun p => edgeCode (pinCode V T p.1) (pinCode V T p.2)

private lemma polyPin (k : Pin) {fV fT : Bits → Bits} (hV : IsPolyTime fV)
    (hT : IsPolyTime fT) : IsPolyTime (fun s => pinCode (fV s) (fT s) k) := by
  by_cases h : k = 1
  · simp only [pinCode, h, ↓reduceIte]
    exact polyAppend (hV.comp polyDelimit)
      (polyAppend ((polyAppend (polyConst [true]) hT).comp polyDelimit) (polyConst [true]))
  · simp only [pinCode, h, ↓reduceIte]
    exact polyAppend (hV.comp polyDelimit) (polyAppend (hT.comp polyDelimit) (polyConst _))

private lemma polyCell {fV fT : Bits → Bits} (hV : IsPolyTime fV) (hT : IsPolyTime fT) :
    IsPolyTime (fun s => cellBits (fV s) (fT s)) :=
  polyFlat (g := fun p s => edgeCode (pinCode (fV s) (fT s) p.1) (pinCode (fV s) (fT s) p.2))
    links fun p _ => (polyPack (polyPin p.1 hV hT) (polyPin p.2 hV hT)).comp polyDelimit

private def innerBody (s : Bits) : Bits :=
  cellBits (firstFrame (afterFrame s)) (afterFrame (afterFrame s))

private lemma polyInner : IsPolyTime innerBody :=
  polyCell (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private def pairCode (p : V × V) : Bits := edgeCode (bitEncode (label p.1)) (bitEncode (label p.2))

private def cellCode (t v : ℕ) : Bits := (cell v t).flatMap pairCode

private lemma inner_eq (v t : ℕ) :
    innerBody (pack [] (pack (unary v) (unary t))) = cellCode t v := by
  simp only [innerBody, snd_pack, fst_pack, cellBits, cell, List.flatMap_map, pairCode,
    Prod.map_fst, Prod.map_snd, pin_code, cellCode]

-- Split a frame `1^u 0 1^w` into its two unary blocks.
private def oneStep (keep : Bool) (q b : Bool) : Bool × Bits :=
  if q then (true, if keep then [] else [b])
  else if b then (false, if keep then [true] else []) else (true, [])

private def ones (keep : Bool) : Bits → Bits := scan (oneStep keep) (fun _ => []) false

private lemma ones_rest (keep : Bool) (r : Bits) :
    scan (oneStep keep) (fun _ => []) true r = if keep then [] else r := by
  induction r with
  | nil => cases keep <;> rfl
  | cons b r ih => cases keep <;> simp_all [scan, oneStep]

private lemma ones_split (keep : Bool) (u : ℕ) (r : Bits) :
    ones keep (List.replicate u true ++ false :: r) =
      if keep then List.replicate u true else r := by
  induction u with
  | zero => simpa [ones, scan, oneStep] using ones_rest keep r
  | succ u ih => cases keep <;> simp_all [ones, scan, oneStep, List.replicate_succ]

private lemma polyOnes (keep : Bool) : IsPolyTime (ones keep) := polyScan _ _ _

private def labelBits (X T : Bits) : Bits := delimit X ++ (delimit T ++ [true, true, true])

private lemma label_two (u t : ℕ) :
    bitEncode (label (u, t, 2)) = labelBits (unary u) (unary t) := by
  simp only [label, code_number, labelBits, List.append_assoc]
  rfl

private lemma polyLabel {fX fT : Bits → Bits} (hX : IsPolyTime fX) (hT : IsPolyTime fT) :
    IsPolyTime (fun s => labelBits (fX s) (fT s)) :=
  polyAppend (hX.comp polyDelimit) (polyAppend (hT.comp polyDelimit) (polyConst _))

private def outerBody (s : Bits) : Bits :=
  edgeCode (labelBits (ones true (firstFrame s)) (firstFrame (afterFrame s)))
      (labelBits (ones false (firstFrame s)) (firstFrame (afterFrame s))) ++
    emitMany innerBody (afterFrame (afterFrame s)) (firstFrame (afterFrame s))

private lemma polyOuter : IsPolyTime outerBody := by
  have hT := polyAfterFrame.comp polyFirstFrame
  exact polyAppend ((polyPack (polyLabel (polyFirstFrame.comp (polyOnes true)) hT)
      (polyLabel (polyFirstFrame.comp (polyOnes false)) hT)).comp polyDelimit)
    (polyMany polyInner (polyAfterFrame.comp polyAfterFrame) hT)

private lemma zipIdx_flat {α : Type} (l : List α) (F : ℕ → Bits) (k : ℕ) :
    (l.zipIdx k).flatMap (fun p => F p.2) = (List.range' k l.length).flatMap F := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact congrArg (F k ++ ·) (ih (k + 1))

private def itemCode (e : Edge) : Bits :=
  List.replicate e.1 true ++ false :: List.replicate e.2 true

private def idle (n : ℕ) : Bits := frames (fun _ : Unit => ([] : Bits)) (List.replicate n ())

private lemma outer_eq (n t : ℕ) (e : Edge) :
    outerBody (pack (itemCode e) (pack (unary t) (idle n))) = (row n (e, t)).flatMap pairCode := by
  have hm := many_eq (fun _ : Unit => ([] : Bits)) (List.replicate n ()) innerBody (unary t)
    (fun _ i => cellCode t i) (fun _ i => inner_eq i t)
  rw [zipIdx_flat _ (cellCode t), List.length_replicate, ← List.range_eq_range'] at hm
  simp only [outerBody, fst_pack, snd_pack, itemCode, ones_split, ↓reduceIte,
    Bool.false_eq_true, idle, hm, row, List.flatMap_cons, List.flatMap_assoc]
  rw [pairCode, label_two, label_two]
  rfl

private lemma code_list (l : List (V × V)) :
    bitEncode (l.map (Prod.map label label)) = l.flatMap pairCode := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (pairCode p ++ ·) ih

private lemma emit_eq (n : ℕ) (es : List Edge) :
    emitMany outerBody (frames itemCode es) (idle n) =
      bitEncode ((board n es).map (Prod.map label label)) := by
  rw [many_eq itemCode es outerBody (idle n) (fun e t => (row n (e, t)).flatMap pairCode)
    (fun e t => outer_eq n t e), code_list, board, List.flatMap_assoc]

/-! The three input sweeps over `encodeE n es`. -/

private abbrev Out := Fin 3 → Bool → Bits

private def stepper (out : Out) (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
  (if b then q else if q = 1 then 2 else 1, out q b)

private def sweep (out : Out) (fin : Bits) : Bits → Bits := scan (stepper out) (fun _ => fin) 0

private lemma polySweep (out : Out) (fin : Bits) : IsPolyTime (sweep out fin) := polyScan _ _ _

private lemma scan_ones (out : Out) (F : Fin 3 → Bits) (q : Fin 3) (k : ℕ) (r : Bits) :
    scan (stepper out) F q (List.replicate k true ++ r) =
      (List.replicate k (out q true)).flatten ++ scan (stepper out) F q r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.append_assoc]
    rw [← ih]
    rfl

private lemma scan_f0 (out : Out) (F : Fin 3 → Bits) (x : Bits) :
    scan (stepper out) F 0 (false :: x) = out 0 false ++ scan (stepper out) F 1 x := rfl

private lemma scan_f1 (out : Out) (F : Fin 3 → Bits) (x : Bits) :
    scan (stepper out) F 1 (false :: x) = out 1 false ++ scan (stepper out) F 2 x := rfl

private lemma scan_f2 (out : Out) (F : Fin 3 → Bits) (x : Bits) :
    scan (stepper out) F 2 (false :: x) = out 2 false ++ scan (stepper out) F 1 x := rfl

private lemma scan_edges (out : Out) (F : Fin 3 → Bits) (es : List Edge) :
    scan (stepper out) F 1
        (es.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      (es.flatMap fun e => (List.replicate e.1 (out 1 true)).flatten ++ (out 1 false ++
        ((List.replicate e.2 (out 2 true)).flatten ++ out 2 false))) ++ F 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      scan_ones, scan_f1, scan_f2, ih]

private lemma sweep_encodeE (out : Out) (fin : Bits) (n : ℕ) (es : List Edge) :
    sweep out fin (encodeE n es) =
      (List.replicate n (out 0 true)).flatten ++ (out 0 false ++
        ((es.flatMap fun e => (List.replicate e.1 (out 1 true)).flatten ++ (out 1 false ++
          ((List.replicate e.2 (out 2 true)).flatten ++ out 2 false))) ++ fin)) := by
  rw [sweep, show encodeE n es = List.replicate n true ++ false :: (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) from rfl,
    scan_ones, scan_f0, scan_edges]

private lemma flat_nil (k : ℕ) : (List.replicate k ([] : Bits)).flatten = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma flatMap_nil {α : Type} (l : List α) : (l.flatMap fun _ => ([] : Bits)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma rep_flat {α : Type} (k : ℕ) (a : α) (g : α → Bits) :
    (List.replicate k a).flatMap g = (List.replicate k (g a)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]

private lemma delimit_ones (k : ℕ) (r : Bits) :
    delimit (List.replicate k true ++ r) =
      (List.replicate k [true, true]).flatten ++ delimit r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.append_assoc, ← ih]
    rfl

private lemma delimit_item (e : Edge) :
    delimit (itemCode e) = (List.replicate e.1 [true, true]).flatten ++ ([true, false] ++
      ((List.replicate e.2 [true, true]).flatten ++ [false])) := by
  rw [itemCode, delimit_ones]
  change _ ++ (true :: false :: delimit (List.replicate e.2 true)) = _
  rw [← List.append_nil (List.replicate e.2 true), delimit_ones]
  rfl

private def itemOut : Out := fun q b =>
  if q = 0 then [] else if b then [true, true] else if q = 1 then [true, false] else [false]

private lemma sweep_items (n : ℕ) (es : List Edge) :
    sweep itemOut [] (encodeE n es) = frames itemCode es := by
  rw [sweep_encodeE]
  simp [itemOut, frames, delimit_item]

private def idleOut : Out := fun q b => if q = 0 then (if b then [false] else []) else []

private lemma sweep_idle (n : ℕ) (es : List Edge) : sweep idleOut [] (encodeE n es) = idle n := by
  rw [sweep_encodeE, idle, frames, rep_flat]
  simp [idleOut, flatMap_nil, delimit]

private def countOut : Out := fun q b =>
  if q = 0 then (if b then [true, true] else [])
  else if q = 2 then (if b then [] else [true, true]) else []

private lemma flat_two (k : ℕ) :
    (List.replicate k [true, true]).flatten = List.replicate (2 * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    rfl

private lemma flatMap_two {α : Type} (l : List α) :
    (l.flatMap fun _ => [true, true]) = List.replicate (2 * l.length) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 1 + 1 by
      ring]
    rfl

private lemma sweep_count (n : ℕ) (es : List Edge) :
    sweep countOut (List.replicate 19 true) (encodeE n es) = bitEncode (count n es.length) := by
  rw [sweep_encodeE, count, code_number]
  simp only [countOut, flat_nil, flat_two, ↓reduceIte, Bool.false_eq_true, List.nil_append,
    Fin.isValue, Fin.reduceEq, flatMap_two]
  rw [show [true] = List.replicate 1 true from rfl, unary]
  simp only [← List.replicate_add]
  congr 1

private def emitAll (x : Bits) : Bits :=
  delimit (sweep countOut (List.replicate 19 true) x) ++
    (delimit (emitMany outerBody (sweep itemOut [] x) (sweep idleOut [] x)) ++
      bitEncode (3 : ℕ))

private lemma polyEmitAll : IsPolyTime emitAll :=
  polyPack (polySweep _ _)
    (polyPack (polyMany polyOuter (polySweep _ _) (polySweep _ _)) (polyConst _))

private lemma code_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma emitAll_eq (n : ℕ) (es : List Edge) :
    emitAll (encodeE n es) = bitEncode (output n es) := by
  rw [emitAll, sweep_count, sweep_items, sweep_idle, emit_eq, output, code_pair, code_pair]

private lemma emit_correct {n : ℕ} {es : List Edge} (hg : Good n es) :
    col3Dec (encodeE n es) = coloringK15TriangleFreeDec (emitAll (encodeE n es)) := by
  rw [emitAll_eq]
  exact correct hg

end Helpers

/-- **SAT reduces to GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Maffray and Preissmann (1996); Golovach, Johnson, Paulusma
and Song (2017), Theorem 21(i).6. -/
public theorem satDec_polyManyOneRed_coloringK15TriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coloringK15TriangleFreeDec
    := by
  refine ⟨emitAll ∘ reduceCol, isPolyTime_reduceCol.comp polyEmitAll, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    exact emit_correct fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    exact emit_correct (by unfold Good; decide)

end MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree
