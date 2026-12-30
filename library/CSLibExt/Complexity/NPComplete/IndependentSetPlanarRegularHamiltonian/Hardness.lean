/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Language
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.CubicTile.HamiltonianHardness
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Strip
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Combinatorics.SimpleGraph.BergeGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Raising the degree of a planar cubic Hamiltonian instance

Number the output in tour order. For degree four, a block visits the two endpoints of an
alternate edge with six new vertices in between. For degree five, each old vertex is followed
by twenty-four new vertices before the next old vertex. The old edges remain present.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

open SimpleGraph Finset Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp (edgeGraph)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance
  TriangleFreeIndependentSetFeasible)
open MetaMathlibExt.BitstringEncoding

noncomputable section

variable {d : Bool} {n : ℕ} {es : List (ℕ × ℕ)}

private def count (d : Bool) (n : ℕ) := if d then n else n / 2
private def size (d : Bool) (n : ℕ) := if d then 25 * n else 4 * n
private def first (d : Bool) (r : ℕ) := if d then r else 2 * r
private def next (d : Bool) (n r : ℕ) :=
  if first d r + 1 < n then first d r + 1 else 0

-- At degree four, vertices 2r and 2r+1 have positions 8r and 8r+7.
private def old (d : Bool) (i : ℕ) := if d then 25 * i else 7 * i - 6 * (i / 2)
private def fresh (d : Bool) (r i : ℕ) := (if d then 25 else 8) * r + 1 + i

private def chunk (B : Piece d) (n r : ℕ) : List (ℕ × ℕ) :=
  (old d (first d r), fresh d r 0) :: (old d (next d n r), fresh d r (width d - 1)) ::
    B.edges.map fun e ↦ (fresh d r e.1, fresh d r e.2)

private def rows (B : Piece d) (n : ℕ) (es : List (ℕ × ℕ)) :=
  (es.map fun e ↦ (old d e.1, old d e.2)) ++ (List.range (count d n)).flatMap (chunk B n)

private def orient (e : ℕ × ℕ) := if e.1 < e.2 then e else (e.2, e.1)

private def output (B : Piece d) (n : ℕ) (es : List (ℕ × ℕ)) :=
  ((rows B n es).map orient).dedup

private def expand (B : Piece d) (x : TriangleFreeIndependentSetInstance) :
    TriangleFreeIndependentSetInstance :=
  (size d x.1, output B x.1 x.2.1, x.2.2 + count d x.1 * gain d)

-- A short input can encode a very large vertex count. Limit the scan by the number of
-- explicit endpoints, not by a polynomial in that binary number.
private def capped (B : Piece d) (x : TriangleFreeIndependentSetInstance) :
    TriangleFreeIndependentSetInstance :=
  let es := x.2.1
  let blocks := (List.range (es ++ es).length).take (count d x.1)
  let out := (es.map fun e ↦ (old d e.1, old d e.2)) ++ blocks.flatMap (chunk B x.1)
  (size d x.1, (out.map orient).dedup, x.2.2 + count d x.1 * gain d)

private theorem poly_capped (B : Piece d) : PolyRaw (capped B) := by
  change PolyRaw (fun x : TriangleFreeIndependentSetInstance ↦ capped B x)
  cases d <;> unfold capped chunk orient <;>
    simp only [old, fresh, next, first, count, size, Bool.false_eq_true, ite_false, ite_true] <;>
    fun_prop

private theorem capped_eq (B : Piece d) (K : ℕ) (h : n ≤ 2 * es.length) :
    capped B (n, es, K) = expand B (n, es, K) := by
  have hc : count d n ≤ (es ++ es).length := by
    rw [List.length_append]
    unfold count
    split <;> omega
  simp only [capped, expand, output, rows, List.take_range, min_eq_left hc]

private abbrev Vertex (d : Bool) (n : ℕ) := Fin n ⊕ Fin (count d n) × Fin (width d)

private def label (d : Bool) (n : ℕ) : Vertex d n → ℕ :=
  Sum.elim (fun i ↦ old d i.val) (fun z ↦ fresh d z.1.val z.2.val)

private theorem label_lt (x : Vertex d n) : label d n x < size d n := by
  rcases x with i | ⟨r, a⟩
  · cases d <;> simp [label, old, size]
    omega
  have hr := r.isLt
  have ha := a.isLt
  cases d <;> simp [label, fresh, size, count, width] at hr ha ⊢ <;> omega

private theorem old_ne_fresh (d : Bool) (i r a : ℕ) (ha : a < width d) :
    old d i ≠ fresh d r a := by
  cases d
  · change a < 6 at ha
    change 7 * i - 6 * (i / 2) ≠ 8 * r + 1 + a
    by_cases k : r < i / 2 <;> by_cases l : i = 2 * (i / 2) <;> omega
  · change a < 24 at ha
    change 25 * i ≠ 25 * r + 1 + a
    omega

private theorem label_inj (d : Bool) (n : ℕ) : Function.Injective (label d n) := by
  rintro (i | ⟨r, a⟩) (j | ⟨s, b⟩) h
  · cases d <;> simp [label, old] at h ⊢ <;> omega
  · exact (old_ne_fresh d i s b b.isLt h).elim
  · exact (old_ne_fresh d j r a a.isLt h.symm).elim
  · have ha := a.isLt
    have hb := b.isLt
    have eq : r = s := by
      cases d <;> simp [label, fresh, width] at ha hb h <;> omega
    subst s
    have hab : a = b := Fin.ext (Nat.add_left_cancel (show
      (if d then 25 else 8) * r.val + 1 + a.val = _ + b.val from h))
    rw [hab]

private def numbering (d : Bool) (hn : n % 2 = 0) : Vertex d n ≃ Fin (size d n) :=
  Equiv.ofBijective (fun x ↦ ⟨label d n x, label_lt x⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h ↦ label_inj d n (congrArg Fin.val h), ?_⟩
    cases d <;> simp [Vertex, size, count, width] <;> omega)

private theorem label_eq (d : Bool) (hn : n % 2 = 0) (x : Vertex d n) :
    (numbering d hn x).val = label d n x := rfl

private def left (d : Bool) (n : ℕ) (r : Fin (count d n)) : Fin n :=
  ⟨first d r.val, by have h := r.isLt; cases d <;> simp [first, count] at h ⊢ <;> omega⟩

private def right (d : Bool) (n : ℕ) (r : Fin (count d n)) : Fin n :=
  ⟨next d n r.val, by have := (left d n r).isLt; unfold next; split <;> omega⟩

private theorem width_pos (d : Bool) : 1 < width d := by cases d <;> decide

private def links (d : Bool) (i : Fin n) (r : Fin (count d n)) (a : Fin (width d)) : Prop :=
  i = left d n r ∧ a.val = 0 ∨ i = right d n r ∧ a.val = width d - 1

private def arc (B : Piece d) (es : List (ℕ × ℕ)) : Vertex d n → Vertex d n → Prop
  | .inl i, .inl j => (i.val, j.val) ∈ es
  | .inl i, .inr (r, a) => links d i r a
  | .inr _, .inl _ => False
  | .inr (r, a), .inr (s, b) => r = s ∧ (a.val, b.val) ∈ B.edges

open Classical in
private structure Source (n : ℕ) (es : List (ℕ × ℕ)) : Prop where
  big : 6 ≤ n
  even : n % 2 = 0
  valid : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  tour : ∀ i j : Fin n, CubicTile.Consecutive n i.val j.val → (edgeGraph n es).Adj i j
  cubic : (edgeGraph n es).IsRegularOfDegree 3
  plane : (edgeGraph n es).IsPlanar

private theorem row_iff (B : Piece d) (S : Source n es) (x y : ℕ) :
    (x, y) ∈ rows B n es ↔ ∃ i j : Vertex d n, arc B es i j ∧
      label d n i = x ∧ label d n j = y := by
  have hw := width_pos d
  simp only [rows, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, chunk,
    List.mem_cons]
  constructor
  · rintro (⟨⟨i, j⟩, he, e⟩ | ⟨r, hr, h⟩)
    · obtain ⟨hi, hj, _⟩ := S.valid (i, j) he
      exact ⟨.inl ⟨i, hi⟩, .inl ⟨j, hj⟩, he, Prod.mk.inj e⟩
    let q : Fin (count d n) := ⟨r, hr⟩
    rcases h with h | h | ⟨⟨a, b⟩, he, h⟩
    · exact ⟨.inl (left d n q), .inr (q, ⟨0, by omega⟩),
        show links _ _ _ _ from .inl ⟨rfl, rfl⟩, Prod.mk.inj h.symm⟩
    · exact ⟨.inl (right d n q), .inr (q, ⟨width d - 1, by omega⟩),
        show links _ _ _ _ from .inr ⟨rfl, rfl⟩, Prod.mk.inj h.symm⟩
    · have hab : a < b ∧ b < width d := B.bounds (a, b) he
      exact ⟨.inr (q, ⟨a, by omega⟩), .inr (q, ⟨b, hab.2⟩), by exact ⟨rfl, he⟩, Prod.mk.inj h⟩
  · rintro ⟨i | ⟨r, a⟩, j | ⟨s, b⟩, h, rfl, rfl⟩
    · exact .inl ⟨(i.val, j.val), h, rfl⟩
    · right
      refine ⟨s, s.isLt, ?_⟩
      change links d i s b at h
      rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · left
        simp only [label, Sum.elim_inl, Sum.elim_inr, left, hb]
      · right; left
        simp only [label, Sum.elim_inl, Sum.elim_inr, right, hb]
    · exact False.elim h
    · obtain ⟨rfl, he⟩ : r = s ∧ (a.val, b.val) ∈ B.edges := h
      exact .inr ⟨r, r.isLt, .inr (.inr ⟨(a.val, b.val), he, rfl⟩)⟩

private theorem arc_ne (B : Piece d) (S : Source n es) {i j : Vertex d n}
    (h : arc B es i j) : i ≠ j := by
  rintro rfl
  rcases i with a | ⟨r, a⟩
  · exact (S.valid (a, a) h).2.2 rfl
  · have he : (a.val, a.val) ∈ B.edges := (show r = r ∧ _ from h).2
    exact (B.bounds _ he).1.ne rfl

private theorem oriented (B : Piece d) (S : Source n es) {e : ℕ × ℕ}
    (he : e ∈ output B n es) : e.1 < e.2 ∧ e.2 < size d n := by
  obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp he)
  obtain ⟨i, j, ha, rfl, rfl⟩ := (row_iff B S x y).mp h
  have hn := (label_inj d n).ne (arc_ne B S ha)
  have hi := label_lt i
  have hj := label_lt j
  simp only [orient]
  split <;> simp only <;> omega

private def graph (B : Piece d) (n : ℕ) (es : List (ℕ × ℕ)) :=
  edgeGraph (size d n) (output B n es)

private theorem sym_rows (B : Piece d) (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ output B n es ∨ (y, x) ∈ output B n es ↔
      (x, y) ∈ rows B n es ∨ (y, x) ∈ rows B n es := by
  simp only [output, List.mem_dedup, List.mem_map]
  constructor
  · rintro (⟨⟨a, b⟩, h, he⟩ | ⟨⟨a, b⟩, h, he⟩) <;>
      simp only [orient] at he <;> split at he <;> cases he <;> first | exact .inl h | exact .inr h
  · rintro (h | h)
    · by_cases hxy : x < y
      · exact .inl ⟨(x, y), h, by simp [orient, hxy]⟩
      exact .inr ⟨(x, y), h, by simp [orient, hxy]⟩
    · by_cases hyx : y < x
      · exact .inr ⟨(y, x), h, by simp [orient, hyx]⟩
      exact .inl ⟨(y, x), h, by simp [orient, hyx]⟩

private theorem graph_iff (B : Piece d) (S : Source n es) (i j : Vertex d n) :
    (graph B n es).Adj (numbering d S.even i) (numbering d S.even j) ↔
      arc B es i j ∨ arc B es j i := by
  have hh (a b : Vertex d n) : (label d n a, label d n b) ∈ rows B n es ↔ arc B es a b := by
    rw [row_iff B S]
    constructor
    · rintro ⟨u, v, h, h₁, h₂⟩
      rwa [← label_inj d n h₁, ← label_inj d n h₂]
    exact fun h ↦ ⟨a, b, h, rfl, rfl⟩
  rw [graph, edgeGraph, fromRel_adj, sym_rows, label_eq, label_eq, hh, hh]
  exact and_iff_right_of_imp fun h ↦ (numbering d S.even).injective.ne
    (h.elim (arc_ne B S) (fun a ↦ (arc_ne B S a).symm))

private theorem old_adj (B : Piece d) (S : Source n es) (i j : Fin n) :
    (graph B n es).Adj (numbering d S.even (.inl i)) (numbering d S.even (.inl j)) ↔
      (edgeGraph n es).Adj i j := by
  rw [graph_iff B S, edgeGraph, fromRel_adj]
  exact (and_iff_right_of_imp (fun h ↦ h.elim (fun e ↦ ne_of_apply_ne Fin.val
    (S.valid _ e).2.2) fun e ↦ ne_of_apply_ne Fin.val (S.valid _ e).2.2.symm)).symm

private theorem connects (S : Source n es) (d : Bool) (r : Fin (count d n)) :
    (edgeGraph n es).Adj (left d n r) (right d n r) := by
  apply S.tour
  have h := (left d n r).isLt
  change first d r < n at h
  change CubicTile.Consecutive n (first d r) (next d n r)
  unfold CubicTile.Consecutive next
  split <;> omega

private theorem different (h : 6 ≤ n) (d : Bool) (r s : Fin (count d n))
    (he : ({left d n r, right d n r} : Set _) = {left d n s, right d n s}) : r = s := by
  have noFlip (i j : ℕ) (hi : i < n) (hj : j < n)
      (e : i = if j + 1 < n then j + 1 else 0)
      (f : (if i + 1 < n then i + 1 else 0) = j) : False := by
    split at e <;> split at f <;> omega
  rcases Set.pair_eq_pair_iff.mp he with ⟨e, _⟩ | ⟨e, f⟩
  · have heq : first d r = first d s := congrArg Fin.val e
    cases d <;> simp [first] at heq <;> omega
  · exact (noFlip (first d r) (first d s) (left d n r).isLt (left d n s).isLt
      (congrArg Fin.val e) (congrArg Fin.val f)).elim

private theorem planar (B : Piece d) (S : Source n es) : (graph B n es).IsPlanar := by
  have hn := S.big
  let E := numbering d S.even
  apply planar_insertion B E (left d n) (right d n) S.plane (connects S d) (different hn d)
  have sub (i j : Vertex d n) (h : arc B es i j) :
      (∃ a b, (edgeGraph n es).Adj a b ∧ E i = E (.inl a) ∧ E j = E (.inl b)) ∨
        ∃ r, InCopy B E (left d n) (right d n) r (E i) (E j) := by
    rcases i with i | ⟨r, a⟩ <;> rcases j with j | ⟨s, b⟩
    · exact .inl ⟨i, j, (old_adj B S i j).mp ((graph_iff B S _ _).mpr (.inl h)), rfl, rfl⟩
    · change links d i s b at h
      right
      refine ⟨s, ?_⟩
      rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · refine ⟨(width d, b.val), by simp [framed, hb], ?_⟩
        simp [site, b.isLt]
      · refine ⟨(width d + 1, b.val), by simp [framed, hb], ?_⟩
        simp [site, b.isLt]
    · exact False.elim h
    · obtain ⟨rfl, he⟩ : r = s ∧ (a.val, b.val) ∈ B.edges := h
      exact .inr ⟨r, (a.val, b.val), by simp [framed, he], by simp [site, a.isLt, b.isLt]⟩
  intro x y h
  obtain ⟨i, rfl⟩ := E.surjective x
  obtain ⟨j, rfl⟩ := E.surjective y
  rcases (graph_iff B S _ _).mp h with a | a
  · exact sub i j a
  rcases sub j i a with ⟨u, v, he, hx, hy⟩ | ⟨r, e, he, hp⟩
  · exact .inl ⟨v, u, he.symm, hy, hx⟩
  exact .inr ⟨r, e, he, (Set.pair_comm _ _).trans hp⟩

private theorem old_step (d : Bool) (he : n % 2 = 0) (i j : Fin n)
    (h : CubicTile.Consecutive (size d n) (old d i) (old d j)) :
    CubicTile.Consecutive n i j := by
  cases d
  · simp only [CubicTile.Consecutive, size, old, Bool.false_eq_true, ite_false] at h ⊢
    by_cases ei : i.val = 2 * (i.val / 2) <;> by_cases ej : j.val = 2 * (j.val / 2) <;> omega
  · simp only [CubicTile.Consecutive, size, old, ite_true] at h ⊢
    omega

private theorem port_step (d : Bool) (he : n % 2 = 0) (i : Fin n)
    (r : Fin (count d n)) (a : Fin (width d))
    (h : CubicTile.Consecutive (size d n) (old d i) (fresh d r a)) : links d i r a := by
  have ha := a.isLt
  have hr := r.isLt
  cases d
  · simp only [CubicTile.Consecutive, size, old, fresh, width, count, links, Fin.ext_iff, left,
      right, next, first, Bool.false_eq_true, ite_false] at ha hr h ⊢
    split <;> by_cases ei : i.val = 2 * (i.val / 2) <;> by_cases k : r.val < i.val / 2 <;>
      by_cases l : r.val = i.val / 2 <;> omega
  · simp only [CubicTile.Consecutive, size, old, fresh, width, count, links, Fin.ext_iff, left,
      right, next, first, ite_true] at ha hr h ⊢
    split <;> by_cases k : i.val ≤ r.val <;> omega

private theorem inner_step (d : Bool) (r s : Fin (count d n)) (a b : Fin (width d))
    (h : CubicTile.Consecutive (size d n) (fresh d r a) (fresh d s b)) :
    r = s ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  have hr := r.isLt
  have hs := s.isLt
  cases d <;> simp only [CubicTile.Consecutive, size, fresh, width, count, Bool.false_eq_true,
    ite_false, ite_true] at ha hb hr hs h <;> by_cases eq : r = s <;> omega

private theorem ham (B : Piece d) (S : Source n es) : (graph B n es).IsHamiltonian := by
  have hn := S.big
  have hm : 3 ≤ size d n := by unfold size; split <;> omega
  refine IsHamiltonian.mono ?_ (isHamiltonian_cycleGraph hm)
  intro x y h
  obtain ⟨i, rfl⟩ := (numbering d S.even).surjective x
  obtain ⟨j, rfl⟩ := (numbering d S.even).surjective y
  have e := cycleGraph_adj_val h
  rw [label_eq, label_eq] at e
  have hc : CubicTile.Consecutive (size d n) (label d n i) (label d n j) := by
    unfold CubicTile.Consecutive
    omega
  rcases i with i | ⟨r, a⟩ <;> rcases j with j | ⟨s, b⟩
  · exact (old_adj B S i j).mpr (S.tour _ _ (old_step d S.even i j hc))
  · exact (graph_iff B S _ _).mpr (.inl (port_step d S.even i s b hc))
  · apply Adj.symm
    apply (graph_iff B S _ _).mpr
    left
    apply port_step d S.even j r a
    change CubicTile.Consecutive _ (fresh d r a) (old d j) at hc
    unfold CubicTile.Consecutive at hc ⊢
    tauto
  · obtain ⟨rfl, h | h⟩ := inner_step d r s a b hc
    · exact (graph_iff B S _ _).mpr (.inl (show r = r ∧ (a.val, b.val) ∈ B.edges from
        ⟨rfl, by rw [← h]; exact B.step _ (by omega)⟩))
    · exact (graph_iff B S _ _).mpr (.inr (show r = r ∧ (b.val, a.val) ∈ B.edges from
        ⟨rfl, by rw [← h]; exact B.step _ (by omega)⟩))

private def before (d : Bool) (ev : n % 2 = 0) (s : Finset (Fin (size d n))) :=
  univ.filter fun i : Fin n ↦ numbering d ev (.inl i) ∈ s

private def inside (d : Bool) (ev : n % 2 = 0) (s : Finset (Fin (size d n)))
    (r : Fin (count d n)) :=
  (univ.filter fun a : Fin (width d) ↦ numbering d ev (.inr (r, a)) ∈ s).image Fin.val

private theorem inside_mem (d : Bool) (ev : n % 2 = 0) (s : Finset (Fin (size d n)))
    (r : Fin (count d n)) (a : Fin (width d)) :
    a.val ∈ inside d ev s r ↔ numbering d ev (.inr (r, a)) ∈ s := by
  simp [inside, Fin.val_injective.eq_iff]

private theorem inside_sub (d : Bool) (ev : n % 2 = 0) (s : Finset (Fin (size d n)))
    (r : Fin (count d n)) : inside d ev s r ⊆ range (width d) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr a.isLt

private theorem count_parts (d : Bool) (ev : n % 2 = 0) (s : Finset (Fin (size d n))) :
    s.card = (before d ev s).card + ∑ r, (inside d ev s r).card := by
  rw [card_eq_sum_ite (subset_univ s), ← Equiv.sum_comp (numbering d ev), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [inside, before, card_image_of_injective _ Fin.val_injective, card_filter]

private theorem slice_ext {s t : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (ht : t ⊆ range w)
    (h : ∀ a : Fin w, a.val ∈ s ↔ a.val ∈ t) : s = t := by
  ext i
  by_cases hi : i < w
  · exact h ⟨i, hi⟩
  exact iff_of_false (fun h ↦ hi (mem_range.mp (hs h))) (fun h ↦ hi (mem_range.mp (ht h)))

private theorem upper (B : Piece d) (S : Source n es) {s : Finset (Fin (size d n))}
    (h : (graph B n es).IsIndepSet (s : Set _)) :
    (edgeGraph n es).IsIndepSet (before d S.even s : Set _) ∧
      s.card ≤ (before d S.even s).card + count d n * gain d := by
  have avoid {i j} (hi : numbering d S.even i ∈ s) (hj : numbering d S.even j ∈ s)
      (ha : arc B es i j) : False := by
    have e := (graph_iff B S _ _).mpr (.inl ha)
    exact h hi hj e.ne e
  constructor
  · intro i hi j hj _ he
    have e := (old_adj B S i j).mpr he
    exact h (mem_filter.mp hi).2 (mem_filter.mp hj).2 e.ne e
  have bound (r : Fin (count d n)) : (inside d S.even s r).card ≤ gain d := by
    apply B.upper _ (inside_sub _ _ _ _)
    rintro ⟨a, b⟩ hab ha hb
    have e : a < b ∧ b < width d := B.bounds (a, b) hab
    exact avoid ((inside_mem d S.even s r ⟨a, e.1.trans e.2⟩).mp ha)
      ((inside_mem d S.even s r ⟨b, e.2⟩).mp hb) (show r = r ∧ (a, b) ∈ B.edges from ⟨rfl, hab⟩)
  rw [count_parts d S.even s]
  exact Nat.add_le_add_left (by simpa using sum_le_sum (s := univ) (fun r _ ↦ bound r)) _

private theorem lower (B : Piece d) (S : Source n es) {u : Finset (Fin n)}
    (hu : (edgeGraph n es).IsIndepSet (u : Set _)) :
    ∃ s : Finset (Fin (size d n)), s.card = u.card + count d n * gain d ∧
      (graph B n es).IsIndepSet (s : Set _) := by
  choose t ht hf hcard hport using fun r : Fin (count d n) ↦
    B.attain (decide (left d n r ∈ u))
  let take : Vertex d n → Prop := Sum.elim (· ∈ u) fun z ↦ z.2.val ∈ t z.1
  classical
  let E := numbering d S.even
  let s := univ.filter fun v ↦ take (E.symm v)
  have mem (v) : E v ∈ s ↔ take v := by simp [s]
  have oldPart : before d S.even s = u := by
    ext i
    exact (mem_filter.trans (and_iff_right (mem_univ i))).trans (mem (.inl i))
  have newPart (r) : inside d S.even s r = t r := by
    apply slice_ext (inside_sub _ _ _ _) (ht r)
    intro a
    exact (inside_mem _ _ _ _ _).trans (mem (.inr (r, a)))
  have safe (i j) (a : arc B es i j) (hi : take i) (hj : take j) : False := by
    rcases i with i | ⟨r, p⟩ <;> rcases j with j | ⟨q, b⟩
    · have hadj := (old_adj B S i j).mp ((graph_iff B S _ _).mpr (.inl a))
      exact hu hi hj hadj.ne hadj
    · have h := hport q
      simp only [decide_eq_true_eq] at h
      change i ∈ u at hi
      change b.val ∈ t q at hj
      change links d i q b at a
      rcases a with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · rw [ite_eq_left hi] at h
        exact h (hb ▸ hj)
      · have he := connects S d q
        have hl : left d n q ∉ u := fun h ↦ hu h hi he.ne he
        rw [ite_eq_right hl] at h
        exact h (hb ▸ hj)
    · exact False.elim a
    · obtain ⟨rfl, he⟩ : r = q ∧ (p.val, b.val) ∈ B.edges := a
      exact hf r (p.val, b.val) he hi hj
  refine ⟨s, ?_, ?_⟩
  · rw [count_parts d S.even s, oldPart]
    simp [newPart, hcard]
  intro x hx y hy _ he
  obtain ⟨i, rfl⟩ := E.surjective x
  obtain ⟨j, rfl⟩ := E.surjective y
  rcases (graph_iff B S i j).mp he with h | h
  · exact safe i j h ((mem i).mp hx) ((mem j).mp hy)
  exact safe j i h ((mem j).mp hy) ((mem i).mp hx)

private theorem feasible (B : Piece d) (S : Source n es) (K : ℕ) :
    TriangleFreeIndependentSetFeasible (expand B (n, es, K)) ↔
    ∃ u : Finset (Fin n), K ≤ u.card ∧ (edgeGraph n es).IsIndepSet (u : Set _) := by
  constructor
  · rintro ⟨s, hs, h⟩
    change K + count d n * gain d ≤ s.card at hs
    obtain ⟨hi, hc⟩ := upper B S h
    exact ⟨_, Nat.le_of_add_le_add_right (hs.trans hc), hi⟩
  · rintro ⟨u, hu, hi⟩
    obtain ⟨s, h, hs⟩ := lower B S hi
    exact ⟨s, h.symm ▸ Nat.add_le_add_right hu _, hs⟩

private theorem end_count (d : Bool) (S : Source n es) (i : Fin n) :
    (univ.filter fun r : Fin (count d n) ↦ i = left d n r ∨ i = right d n r).card =
      if d then 2 else 1 := by
  have hn := S.big
  have he := S.even
  have hi := i.isLt
  cases d
  · let r : Fin (count false n) := ⟨i.val / 2, by change _ < n / 2; omega⟩
    have e : (univ.filter fun s : Fin (count false n) ↦
        i = left false n s ∨ i = right false n s) = {r} := by
      ext s
      have hs : s.val < n / 2 := s.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, r, left, right,
        next, first, Bool.false_eq_true, ite_false]
      split <;> omega
    rw [e]
    rfl
  · let r : Fin (count true n) := ⟨i.val, hi⟩
    let q : Fin (count true n) := ⟨if i.val = 0 then n - 1 else i.val - 1, by
      change _ < n
      split <;> omega⟩
    have ne : r ≠ q := by
      simp only [Ne, Fin.ext_iff, r, q]
      split <;> omega
    have e : (univ.filter fun s : Fin (count true n) ↦
        i = left true n s ∨ i = right true n s) = {r, q} := by
      ext s
      have hs : s.val < n := s.isLt
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, r, q,
        left, right, next, first, ite_true]
      split_ifs <;> omega
    rw [e, card_pair ne]
    rfl

open Classical in
private theorem degree_old (B : Piece d) (S : Source n es) (i : Fin n) :
    (graph B n es).degree (numbering d S.even (.inl i)) = if d then 5 else 4 := by
  let s := (graph B n es).neighborFinset (numbering d S.even (.inl i))
  have orig : before d S.even s = (edgeGraph n es).neighborFinset i := by
    ext j
    simp only [before, s, mem_filter, mem_univ, true_and, mem_neighborFinset, old_adj B S]
  have hw := width_pos d
  have hc (r) : (inside d S.even s r).card =
      if i = left d n r ∨ i = right d n r then 1 else 0 := by
    have hm (a : Fin (width d)) : a.val ∈ inside d S.even s r ↔ links d i r a := by
      simp only [inside_mem, s, mem_neighborFinset, graph_iff B S, arc, or_false]
    have ne := (connects S d r).ne
    by_cases hl : i = left d n r
    · have e : inside d S.even s r = {0} := by
        refine slice_ext (inside_sub _ _ _ _)
          (singleton_subset_iff.mpr (mem_range.mpr (by omega))) ?_
        intro a
        rw [hm, mem_singleton]
        simp [links, hl, ne]
      simp [e, hl]
    by_cases hr : i = right d n r
    · have e : inside d S.even s r = {width d - 1} := by
        refine slice_ext (inside_sub _ _ _ _)
          (singleton_subset_iff.mpr (mem_range.mpr (by omega))) ?_
        intro a
        rw [hm, mem_singleton]
        simp [links, hr, ne.symm]
      simp [e, hr]
    have e : inside d S.even s r = ∅ := by
      refine slice_ext (inside_sub _ _ _ _) (empty_subset _) ?_
      intro a
      simp [hm, links, hl, hr]
    simp [e, hl, hr]
  change s.card = _
  rw [count_parts d S.even s, orig, card_neighborFinset_eq_degree, S.cubic i]
  simp_rw [hc]
  rw [sum_boole, end_count d S]
  cases d <;> rfl

open Classical in
private theorem degree_new (B : Piece d) (S : Source n es) (r : Fin (count d n))
    (a : Fin (width d)) :
    (graph B n es).degree (numbering d S.even (.inr (r, a))) = if d then 5 else 4 := by
  let s := (graph B n es).neighborFinset (numbering d S.even (.inr (r, a)))
  have hw := width_pos d
  have orig : (before d S.even s).card = if a.val = 0 ∨ a.val + 1 = width d then 1 else 0 := by
    have hm (i : Fin n) : i ∈ before d S.even s ↔ links d i r a := by
      simp only [before, mem_filter, mem_univ, true_and, s, mem_neighborFinset,
        graph_iff B S, arc, false_or]
    by_cases hz : a.val = 0
    · have e : before d S.even s = {left d n r} := by
        ext i
        simp [hm, links, hz, show 0 ≠ width d - 1 by omega]
      simp [e, hz]
    by_cases hl : a.val = width d - 1
    · have e : before d S.even s = {right d n r} := by
        ext i
        simp [hm, links, hl, show width d - 1 ≠ 0 by omega]
      simp [e, show a.val + 1 = width d by omega]
    have e : before d S.even s = ∅ := by
      ext i
      simp [hm, links, hz, hl]
    simp [e, hz, show a.val + 1 ≠ width d by omega]
  let near := (range (width d)).filter fun j ↦ (a.val, j) ∈ B.edges ∨ (j, a.val) ∈ B.edges
  have row (q) : inside d S.even s q = if r = q then near else ∅ := by
    refine slice_ext (inside_sub _ _ _ _) ?_ ?_
    · split
      · exact filter_subset _ _
      exact empty_subset _
    intro b
    by_cases he : r = q
    · simp [inside_mem, s, graph_iff B S, arc, he, near, b.isLt]
    simp [inside_mem, s, graph_iff B S, arc, he, Ne.symm he]
  change s.card = _
  rw [count_parts d S.even s, orig]
  simp_rw [row, apply_ite Finset.card, card_empty]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), add_comm]
  exact B.regular a.val a.isLt

open Classical in
private theorem regular (B : Piece d) (S : Source n es) :
    (graph B n es).IsRegularOfDegree (if d then 5 else 4) := by
  intro x
  obtain ⟨i | ⟨r, a⟩, rfl⟩ := (numbering d S.even).surjective x
  · exact degree_old B S i
  exact degree_new B S r a

private theorem wellFormed (B : Piece d) (S : Source n es) {K : ℕ} (hk : 0 < K) (hle : K ≤ n) :
    WellFormed (if d then 5 else 4) (expand B (n, es, K)) := by
  refine ⟨⟨List.nodup_dedup _, ?_⟩, ?_, ?_, planar B S, regular B S, ham B S⟩
  · intro e he
    obtain ⟨h, h'⟩ := oriented B S he
    exact ⟨h.trans h', h', h.ne, fun hr ↦ h.asymm (oriented B S hr).1⟩
  · exact Nat.add_pos_left hk _
  · change K + count d n * gain d ≤ size d n
    cases d <;> simp [size, count, gain] <;> omega

open CubicTile (order edges instanceOf denseGrid denseMap)

private theorem gridSource {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    Source (order m n) (edges m n bits) := by
  have hw := IndependentSetCubicHamiltonianPlanar.grid_wellFormed hm hn bits
  have ho := CubicTile.order_lower hm hn
  refine ⟨ho, by unfold order; omega, ?_, ?_, hw.2.1, hw.2.2.2.1⟩
  · intro e he
    obtain ⟨ha, hb, hne, _⟩ := hw.1.2 e he
    exact ⟨ha, hb, hne⟩
  · exact fun i j h ↦ (CubicTile.graph_adj (by omega) i j).mpr (.inl h)

-- All but the final position occur as first coordinates of the forward cycle edges.
private theorem grid_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    order m n ≤ 2 * (edges m n bits).length := by
  have h : range (order m n - 1) ⊆ ((edges m n bits).map Prod.fst).toFinset := by
    intro i hi
    rw [mem_range] at hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, i + 1), CubicTile.mem_edges.mpr
      ⟨by omega, by omega, by omega, .inl (.inl rfl)⟩, rfl⟩)
  have hl := (card_le_card h).trans (List.toFinset_card_le _)
  rw [List.length_map, card_range] at hl
  have := CubicTile.order_lower hm hn
  omega

private theorem grid_correct (B : Piece d) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (bits : List Bool) :
    IndependentSetCubicHamiltonianPlanar.independentSetCubicHamiltonianPlanarDec
        (bitEncode (instanceOf m n bits)) =
      independentSetPlanarRegularHamiltonianDec (if d then 5 else 4)
        (bitEncode (capped B (instanceOf m n bits))) := by
  have hw := IndependentSetCubicHamiltonianPlanar.grid_wellFormed hm hn bits
  have hs := gridSource hm hn bits
  have ht : WellFormed (if d then 5 else 4) (expand B (instanceOf m n bits)) :=
    wellFormed B hs hw.2.2.2.2.1 hw.2.2.2.2.2
  have he : capped B (instanceOf m n bits) = expand B (instanceOf m n bits) :=
    capped_eq B _ (grid_bound hm hn bits)
  rw [he, Bool.eq_iff_iff,
    IndependentSetCubicHamiltonianPlanar.independentSetCubicHamiltonianPlanarDec,
    independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, and_iff_right hw, and_iff_right ht]
  exact (feasible B hs (m * n * 9179)).symm

private theorem reduction (d : Bool) : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (independentSetPlanarRegularHamiltonianDec (if d then 5 else 4)) := by
  obtain ⟨B⟩ := piece_exists d
  obtain ⟨f, hf, henc⟩ := poly_capped B
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨f ∘ denseMap, CubicTile.polyDenseMap.comp hf, ?_⟩
  intro w
  obtain ⟨hm, hn, _⟩ := CubicTile.denseGrid_spec w
  rw [IndependentSetCubicHamiltonianPlanar.denseMap_correct, Function.comp_apply, denseMap, henc]
  exact grid_correct B hm hn (denseGrid w).2.2

/-- **SAT reduces to INDEPENDENT SET on planar `k`-regular Hamiltonian graphs for `k = 4` and `k =
5`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Fleischner, Sabidussi and Sarvanov (2010), Proposition 4.3,
as recorded in Cavallaro (2019) (unrefereed bachelor thesis), Theorem 5.7 ($k = 4$); Cavallaro
(2019), Theorem 5.8 ($k = 5$). -/
public theorem satDec_polyManyOneRed_independentSetPlanarRegularHamiltonian (k : ℕ)
    (_hk : k = 4 ∨ k = 5) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (independentSetPlanarRegularHamiltonianDec k) := by
  rcases _hk with rfl | rfl
  · exact reduction false
  exact reduction true

end

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
