/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Order
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

/-!
# Enumerating the two copies and testing adjacency

For any edge list, we compute a well-formed instance in polynomial time. Its graph
admits an interval filament representation exactly when the two-copy graph of the
associated clauses admits one. Each occurrence carries its clause index, position,
and label. We emit edges only in increasing order of vertex indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open Node Cslib.Complexity.PolynomialEncoding

private abbrev Key := ℕ × ℕ × Bool × ℕ × ℕ
private abbrev Tag := ℕ × Bool × Bool × Key

private abbrev key {L : List Clause} (x : Point L) : Key :=
  (x.1.val, x.2.1.val, x.2.2, label (L.get x.1) x.2.1)

private def emptyKey : Key := (0, 0, false, 0, 0)

private def tag {L : List Clause} : Node (Point L) → Tag
  | mark i y => (0, i, y.isSome, (y.map key).getD emptyKey)
  | path i x => (1, i, true, key x)
  | exit i y => (2, i, y.isSome, (y.map key).getD emptyKey)

private def points (L : List Clause) : List (Point L) :=
  (List.finRange L.length).flatMap fun j =>
    [(j, 0, false), (j, 0, true), (j, 1, false), (j, 1, true),
     (j, 2, false), (j, 2, true), (j, 3, false), (j, 3, true)]

private def block {X : Type} (i : Bool) (ps : List X) : List (Node X) :=
  mark i none :: exit i none :: ps.flatMap fun x => [mark i (some x), path i x, exit i (some x)]

private def nodes (L : List Clause) := block false (points L) ++ block true (points L)

private def arrow (p q : Key) : Bool :=
  (p.2.2.1 && q.2.2.1 && decide (p.1 = q.1) &&
    decide ((if p.2.1 = 3 then 0 else p.2.1 + 1) = q.2.1)) ||
  (!(p.2.2.1 == q.2.2.1) && decide (p.2.2.2.1 = q.2.2.2.1) &&
    decide (p.2.2.2.2 = q.2.2.2.2))

private def same (u v : Tag) : Bool :=
  (u.2.2.1 == v.2.2.1) && decide (u.2.2.2.1 = v.2.2.2.1) &&
  decide (u.2.2.2.2.1 = v.2.2.2.2.1) && (u.2.2.2.2.2.1 == v.2.2.2.2.2.1)

private def forward (u v : Tag) : Bool :=
  let localCopy := u.2.1 == v.2.1
  (decide (u.1 = 1) && localCopy &&
    (decide (v.1 = 1) || (decide (v.1 = 0) && (!v.2.2.1 || same u v)))) ||
  (decide (u.1 = 2) && (!localCopy || decide (v.1 = 2) ||
    (decide (v.1 = 0) && same u v) ||
    (decide (v.1 = 1) && (!u.2.2.1 || !arrow v.2.2.2 u.2.2.2))))

private def linked (u v : Tag) := forward u v || forward v u

private def cell (p q : Tag × ℕ) : List (ℕ × ℕ) :=
  if decide (p.2 < q.2) && linked p.1 q.1 then [(p.2, q.2)] else []

private def indexed (l : List Tag) : IntervalFilamentGraphRecognitionInstance :=
  (l.length, l.zipIdx.flatMap fun p => l.zipIdx.flatMap (cell p))

private theorem nodes_spec (L : List Clause) :
    (nodes L).Nodup ∧ ∀ x, x ∈ nodes L := by
  have hp : (points L).Nodup := by
    unfold points
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, (List.nodup_finRange _).imp fun {i j} hij x hx hy => ?_⟩
    · simp [List.nodup_cons]
    · have hi : x.1 = i := by simp only [List.mem_cons, List.not_mem_nil] at hx; grind
      have hj : x.1 = j := by simp only [List.mem_cons, List.not_mem_nil] at hy; grind
      exact hij (hi.symm.trans hj)
  have mem (x : Point L) : x ∈ points L := by
    obtain ⟨j, p, b⟩ := x
    apply List.mem_flatMap.mpr
    refine ⟨j, by simp, ?_⟩
    fin_cases p <;> cases b <;> simp
  have hb (i : Bool) : (block i (points L)).Nodup := by
    simp only [block, List.nodup_cons, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      List.nodup_flatMap]
    have ht := hp.imp (S := Function.onFun List.Disjoint fun x =>
      [mark i (some x), path i x, exit i (some x)]) (by
        intro x y h z hx hy
        simp only [List.mem_cons, List.not_mem_nil] at hx hy
        grind)
    simp [ht]
  refine ⟨List.nodup_append.mpr ⟨hb false, hb true, ?_⟩, ?_⟩
  · intro a ha b hb he
    subst b
    simp only [block, List.mem_cons, List.mem_flatMap, List.not_mem_nil] at ha hb
    grind
  · rintro (⟨i, _ | x⟩ | ⟨i, x⟩ | ⟨i, _ | x⟩) <;> cases i <;> simp [nodes, block, mem]

private theorem arrow_iff {L : List Clause} (x y : Point L) :
    arrow (key x) (key y) = true ↔ Arc L x y := by
  have hs : ∀ i j : Fin 4, (if i.val = 3 then 0 else i.val + 1) = j.val ↔ i + 1 = j := by
    decide
  simp only [arrow, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, Arc, Prod.ext_iff, and_assoc]
  simp only [decide_eq_true_eq, hs, Fin.val_inj]

private theorem linked_iff {L : List Clause} (u v : Node (Point L)) :
    linked (tag u) (tag v) = true ↔ Link (Arc L) u v := by
  have hn (x y : Point L) : arrow (key x) (key y) = false ↔ ¬Arc L x y := by
    rw [← arrow_iff, Bool.not_eq_true]
  rcases u with ⟨i, _ | x⟩ | ⟨i, x⟩ | ⟨i, _ | x⟩ <;>
    rcases v with ⟨j, _ | y⟩ | ⟨j, y⟩ | ⟨j, _ | y⟩ <;>
    simp [linked, forward, tag, Link, hn, same, Fin.val_inj, Prod.ext_iff, and_assoc] <;> grind

private theorem mem_indexed {l : List Tag} {p q : ℕ} :
    (p, q) ∈ (indexed l).2 ↔ ∃ (hp : p < l.length) (hq : q < l.length),
      p < q ∧ linked l[p] l[q] = true := by
  simp only [indexed, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, i⟩, ha, ⟨b, j⟩, hb, h⟩
    unfold cell at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      dsimp only at ha hb h
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨hi, hj, e⟩
    · contradiction
  · rintro ⟨hp, hq, h, e⟩
    exact ⟨(l[p], p), by simp [hp], (l[q], q), by simp [hq], by simp [cell, h, e]⟩

private theorem indexed_wellFormed (l : List Tag) : WellFormed (indexed l) := by
  constructor
  · have h := List.pairwise_map.mp (List.nodup_zipIdx_map_snd l)
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => List.nodup_flatMap.mpr ⟨fun q _ => ?_,
      h.imp fun {a b} hab x hx hy => ?_⟩, h.imp fun {a b} hab x hx hy => ?_⟩
    · unfold cell
      split <;> simp
    · unfold cell at hx hy
      split at hx <;> split at hy <;> simp_all
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hx
      obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hy
      unfold cell at hc hd
      split at hc <;> split at hd <;> simp_all
  · rintro ⟨p, q⟩ he
    obtain ⟨hp, hq, hlt, -⟩ := mem_indexed.mp he
    refine ⟨hp, hq, hlt.ne, fun h => ?_⟩
    obtain ⟨-, -, hgt, -⟩ := mem_indexed.mp h
    exact hlt.not_ge hgt.le

private theorem correctly_indexed (L : List Clause) :
    ∃ e : Fin (indexed ((nodes L).map tag)).1 ≃ Node (Point L), ∀ u v,
      (Graph (indexed ((nodes L).map tag))).Adj u v ↔ (net (Arc L)).Adj (e u) (e v) := by
  classical
  obtain ⟨nd, all⟩ := nodes_spec L
  let e := (finCongr (List.length_map (f := tag) (as := nodes L))).trans
    (List.Nodup.getEquivOfForallMemList (nodes L) nd all)
  let l := (nodes L).map tag
  have hget (i : Fin l.length) : l[i.val] = tag (e i) := List.getElem_map _
  refine ⟨e, ?_⟩
  change ∀ u v : Fin l.length, (Cslib.Complexity.Karp.edgeGraph l.length (indexed l).2).Adj u v ↔
    (net (Arc L)).Adj (e u) (e v)
  intro u v
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have step (i j : Fin l.length) : (i.val, j.val) ∈ (indexed l).2 ↔
      i < j ∧ Link (Arc L) (e i) (e j) := by
    rw [mem_indexed]
    simp only [i.isLt, j.isLt, hget, linked_iff, exists_true_left, Fin.lt_def]
  rw [step, step]
  constructor
  · rintro ⟨hn, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact ⟨e.injective.ne hn, h⟩
    · exact (net (Arc L)).symm.symm _ _ ⟨e.injective.ne hn.symm, h⟩
  · intro h
    have hn : u ≠ v := fun he => h.ne (congrArg e he)
    exact ⟨hn, (lt_or_gt_of_ne hn).imp (fun hl => ⟨hl, h.2⟩) (fun hl => ⟨hl, h.symm.2⟩)⟩

private theorem raw_clauses : PolyRaw clauses := by
  have choose : PolyRaw chooseColor := by
    have x : PolyRaw (fun i : ℕ => i) := PolyRaw.id
    exact (x.pair (PolyRaw.const 0)).pair ((x.pair (PolyRaw.const 1)).pair
      ((x.pair (PolyRaw.const 2)).pair (PolyRaw.const (0, 3))))
  have forbidColor (k : ℕ) : PolyRaw (fun e : ℕ × ℕ => forbid e k) :=
    (PolyRaw.fst.pair (PolyRaw.const k)).pair ((PolyRaw.snd.pair (PolyRaw.const k)).pair
      (PolyRaw.const ((0, 4), (0, 4))))
  have row : PolyRaw (fun e : ℕ × ℕ =>
      [chooseColor e.1, chooseColor e.2, forbid e 0, forbid e 1, forbid e 2]) :=
    (PolyRaw.fst.comp choose).cons ((PolyRaw.snd.comp choose).cons
      ((forbidColor 0).cons ((forbidColor 1).cons (forbidColor 2).singleton)))
  have hs := PolyRaw.listFlatMap (h := fun l : List (ℕ × ℕ) => l)
    (f := fun _ e => [chooseColor e.1, chooseColor e.2, forbid e 0, forbid e 1, forbid e 2])
    PolyRaw.id (PolyRaw.snd.comp row)
  exact (PolyRaw.const ((0, 3), (0, 4), (0, 4), (0, 4))).cons hs

private theorem raw_keys : PolyRaw (fun L => (points L).map key) := by
  let row (p : Clause × ℕ) : List Key :=
    [(p.2, 0, false, p.1.1), (p.2, 0, true, p.1.1),
     (p.2, 1, false, p.1.2.1), (p.2, 1, true, p.1.2.1),
     (p.2, 2, false, p.1.2.2.1), (p.2, 2, true, p.1.2.2.1),
     (p.2, 3, false, p.1.2.2.2), (p.2, 3, true, p.1.2.2.2)]
  have step (k : ℕ) (b : Bool) {v : Clause → ℕ × ℕ} (h : PolyRaw v) :
      PolyRaw (fun p : Clause × ℕ => (p.2, k, b, v p.1)) :=
    PolyRaw.snd.pair ((PolyRaw.const k).pair ((PolyRaw.const b).pair (PolyRaw.fst.comp h)))
  have v₀ : PolyRaw (fun q : Clause => q.1) := PolyRaw.fst
  have v₁ : PolyRaw (fun q : Clause => q.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have v₂ : PolyRaw (fun q : Clause => q.2.2.1) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have v₃ : PolyRaw (fun q : Clause => q.2.2.2) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd
  have hr : PolyRaw row := (step 0 false v₀).cons ((step 0 true v₀).cons
    ((step 1 false v₁).cons ((step 1 true v₁).cons ((step 2 false v₂).cons
      ((step 2 true v₂).cons ((step 3 false v₃).cons (step 3 true v₃).singleton))))))
  refine (PolyRaw.listFlatMapIdx (h := fun L : List Clause => L) (f := fun _ => row)
    PolyRaw.id (PolyRaw.snd.comp hr)).congr fun L => ?_
  have eq : L.zipIdx = (List.finRange L.length).map fun j => (L.get j, j.val) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_zipIdx]
  rw [eq, List.flatMap_map, points, List.map_flatMap]
  rfl

private theorem raw_names : PolyRaw (fun L => (nodes L).map tag) := by
  have raw (i : Bool) : PolyRaw (fun L => (block i (points L)).map tag) := by
    let row (x : Key) : List Tag := [(0, i, true, x), (1, i, true, x), (2, i, true, x)]
    have term (k : ℕ) : PolyRaw (fun x : Key => (k, i, true, x)) :=
      (PolyRaw.const k).pair ((PolyRaw.const i).pair ((PolyRaw.const true).pair PolyRaw.id))
    have hr : PolyRaw row := (term 0).cons ((term 1).cons (term 2).singleton)
    have ht := PolyRaw.listFlatMap (f := fun _ => row) raw_keys (PolyRaw.snd.comp hr)
    refine ((PolyRaw.const (0, i, false, emptyKey)).cons
      ((PolyRaw.const (2, i, false, emptyKey)).cons ht)).congr fun L => ?_
    simp only [block, List.map_cons, List.map_flatMap, List.flatMap_map]
    rfl
  exact ((raw false).append (raw true)).congr fun L => (List.map_append ..).symm

private theorem raw_arrow : PolyRaw (fun p : Key × Key => arrow p.1 p.2) := by
  have h₀ : PolyRaw (fun x : Key => x.1) := PolyRaw.fst
  have h₁ : PolyRaw (fun x : Key => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have h₂ : PolyRaw (fun x : Key => x.2.2.1) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have h₃ : PolyRaw (fun x : Key => x.2.2.2) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd
  have hnext : PolyRaw (fun x : Key => if x.2.1 = 3 then 0 else x.2.1 + 1) := by
    have hc := (h₁.pair (PolyRaw.const 3)).comp PolyRaw.natEq
    exact (hc.ite (PolyRaw.const 0) (h₁.comp PolyRaw.succ)).congr fun x => by simp
  have eq {u v : Key → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
      PolyRaw (fun p : Key × Key => decide (u p.1 = v p.2)) :=
    ((PolyRaw.fst.comp hu).pair (PolyRaw.snd.comp hv)).comp PolyRaw.natEq
  have hb := PolyRaw.boolOp Bool.and (PolyRaw.fst.comp h₂) (PolyRaw.snd.comp h₂)
  have hd := PolyRaw.boolOp (fun a b => !(a == b)) (PolyRaw.fst.comp h₂) (PolyRaw.snd.comp h₂)
  exact PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hb (eq h₀ h₀)) (eq hnext h₁))
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hd
      (eq (h₃.comp PolyRaw.fst) (h₃.comp PolyRaw.fst)))
      (eq (h₃.comp PolyRaw.snd) (h₃.comp PolyRaw.snd)))

private theorem raw_same : PolyRaw (fun p : Tag × Tag => same p.1 p.2) := by
  have rest : PolyRaw (fun t : Tag => t.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have k := rest.comp PolyRaw.snd
  have eq {f : Tag → ℕ} (h : PolyRaw f) :
      PolyRaw (fun p : Tag × Tag => decide (f p.1 = f p.2)) :=
    ((PolyRaw.fst.comp h).pair (PolyRaw.snd.comp h)).comp PolyRaw.natEq
  have bit {f : Tag → Bool} (h : PolyRaw f) : PolyRaw (fun p : Tag × Tag => f p.1 == f p.2) :=
    PolyRaw.boolOp (· == ·) (PolyRaw.fst.comp h) (PolyRaw.snd.comp h)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (bit (rest.comp PolyRaw.fst)) (eq (k.comp PolyRaw.fst)))
    (eq ((k.comp PolyRaw.snd).comp PolyRaw.fst)))
    (bit (((k.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst))

private theorem raw_forward : PolyRaw (fun p : Tag × Tag => forward p.1 p.2) := by
  have kind (n : ℕ) : PolyRaw (fun u : Tag => decide (u.1 = n)) :=
    (PolyRaw.fst.pair (PolyRaw.const n)).comp PolyRaw.natEq
  have left (n : ℕ) : PolyRaw (fun p : Tag × Tag => decide (p.1.1 = n)) :=
    PolyRaw.fst.comp (kind n)
  have right (n : ℕ) : PolyRaw (fun p : Tag × Tag => decide (p.2.1 = n)) :=
    PolyRaw.snd.comp (kind n)
  have side : PolyRaw (fun u : Tag => u.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have rest : PolyRaw (fun u : Tag => u.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have origin : PolyRaw (fun u : Tag => !u.2.2.1) :=
    PolyRaw.boolOp (fun b _ => !b) (rest.comp PolyRaw.fst) (PolyRaw.const false)
  have localCopy := PolyRaw.boolOp (· == ·) (PolyRaw.fst.comp side) (PolyRaw.snd.comp side)
  have differentCopy := PolyRaw.boolOp (fun a b => !(a == b))
    (PolyRaw.fst.comp side) (PolyRaw.snd.comp side)
  have keys := ((PolyRaw.snd.comp rest).comp PolyRaw.snd).pair
    ((PolyRaw.fst.comp rest).comp PolyRaw.snd)
  have absent := PolyRaw.boolOp (fun b _ => !b) (keys.comp raw_arrow) (PolyRaw.const false)
  have primary := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (left 1) localCopy)
    (PolyRaw.boolOp Bool.or (right 1) (PolyRaw.boolOp Bool.and (right 0)
      (PolyRaw.boolOp Bool.or (PolyRaw.snd.comp origin) raw_same)))
  have escape := PolyRaw.boolOp Bool.and (left 2) (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or differentCopy (right 2))
      (PolyRaw.boolOp Bool.and (right 0) raw_same))
    (PolyRaw.boolOp Bool.and (right 1) (PolyRaw.boolOp Bool.or (PolyRaw.fst.comp origin) absent)))
  exact PolyRaw.boolOp Bool.or primary escape

private theorem raw_indexed : PolyRaw indexed := by
  have pair : PolyRaw (fun p : (Tag × ℕ) × (Tag × ℕ) => (p.1.1, p.2.1)) :=
    (PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)
  have indices : PolyRaw (fun p : (Tag × ℕ) × (Tag × ℕ) => (p.1.2, p.2.2)) :=
    (PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
  have hlink := PolyRaw.boolOp Bool.or raw_forward
    ((PolyRaw.snd.pair PolyRaw.fst).comp raw_forward)
  have hc : PolyRaw (fun p : (Tag × ℕ) × (Tag × ℕ) => cell p.1 p.2) :=
    (PolyRaw.boolOp Bool.and (indices.comp PolyRaw.natLt) (pair.comp hlink)).ite
      indices.singleton PolyRaw.nil
  have row := PolyRaw.listFlatMapIdx (h := fun p : List Tag × (Tag × ℕ) => p.1)
    (f := fun p => cell p.2) PolyRaw.fst (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp hc)
  exact PolyRaw.length.pair (PolyRaw.listFlatMapIdx (h := fun l : List Tag => l)
    (f := fun l p => l.zipIdx.flatMap (cell p)) PolyRaw.id row)

/-- Enumerate the two-copy graph for the clauses of an edge list. -/
public def encodeGraph (es : List (ℕ × ℕ)) : IntervalFilamentGraphRecognitionInstance :=
  indexed ((nodes (clauses es)).map tag)

/-- From the canonical encoding of any edge list, compute the encoded two-copy graph
in polynomial time. -/
public theorem raw_encodeGraph : PolyRaw encodeGraph := by
  exact (raw_clauses.comp raw_names).comp raw_indexed

/-- For every edge list `es`, `encodeGraph es` is well formed. It is feasible exactly when
there exist endpoints `a, b` and functions `f` giving an interval filament representation
of `net (Arc (clauses es))`. -/
public theorem encodeGraph_spec (es : List (ℕ × ℕ)) : WellFormed (encodeGraph es) ∧
    (IntervalFilamentGraphRecognitionFeasible (encodeGraph es) ↔
      ∃ a b f, IsIntervalFilamentRepresentation (net (Arc (clauses es))) a b f) := by
  obtain ⟨e, he⟩ := correctly_indexed (clauses es)
  refine ⟨indexed_wellFormed _, ?_⟩
  constructor
  · rintro ⟨a, b, f, H⟩
    refine ⟨a ∘ e.symm, b ∘ e.symm, f ∘ e.symm, fun u => H.1 _, fun u v hn => ?_⟩
    have h := he (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm.trans (H.2 _ _ (e.symm.injective.ne hn))
  · rintro ⟨a, b, f, H⟩
    exact ⟨a ∘ e, b ∘ e, f ∘ e, fun u => H.1 _, fun u v hn =>
      (he u v).trans (H.2 _ _ (e.injective.ne hn))⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
