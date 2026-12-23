/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphsDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# SAT reduces to Hamiltonian circuit on directed path graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ## The split graph

A key consists of a row and an optional column. The independent side (`false`) has one gate
per row and one slot per cell; the clique (`true`) has a link per row and a port per cell.
The edge list uses the positions in `labels`, with column zero reserved for gates and links.
-/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev Key (n : ℕ) := Fin n × Option (Fin n)
private abbrev Vertex (n : ℕ) := Bool × Key n
private abbrev Label := Bool × ℕ × ℕ
private abbrev Entry := Label × ℕ

private def labels (n : ℕ) : List Label :=
  [false, true].flatMap fun b => (List.range n).flatMap fun i =>
    (0 :: (List.range n).map Nat.succ).map fun k => (b, i, k)

private def meets (E : Edges) (i k j l : ℕ) : Prop :=
  if k = 0 then i = j ∧ (l = 0 ∨ l = 1)
  else if l = 0 then k = j + 1 ∧ (i, j) ∈ E else i = j

open Classical in
private noncomputable def emit (E : Edges) (a b : Entry) : Edges :=
  if a.1.1 = true ∧ (if b.1.1 then a.2 < b.2
      else meets E a.1.2.1 a.1.2.2 b.1.2.1 b.1.2.2) then [(a.2, b.2)] else []

private noncomputable def output (n : ℕ) (E : Edges) : HamiltonianCycleUndirectedInstance :=
  let L := (labels n).zipIdx
  (L.length, L.flatMap fun a => L.flatMap (emit E a))

variable {n : ℕ} {E : Edges} {g : HamiltonianCycleUndirectedInstance}

private def touch (E : Edges) (a b : Key n) : Prop :=
  match a, b with
  | (i, none), (j, none) => i = j
  | (i, none), (j, some l) => i = j ∧ l.val = 0
  | (i, some k), (j, none) => k = j ∧ (i.val, j.val) ∈ E
  | (i, some _), (j, some _) => i = j

private def Model (g : HamiltonianCycleUndirectedInstance) (n : ℕ) (E : Edges) : Prop :=
  ∃ e : Vertex n ≃ Fin g.1,
    (∀ a b, ¬(Graph g).Adj (e (false, a)) (e (false, b))) ∧
    (∀ a b, (Graph g).Adj (e (true, a)) (e (true, b)) ↔ a ≠ b) ∧
    ∀ a b, (Graph g).Adj (e (true, a)) (e (false, b)) ↔ touch E a b

private def tag (v : Vertex n) : Label :=
  (v.1, v.2.1.val, v.2.2.elim 0 fun j => j.val + 1)

private theorem tag_inj : Function.Injective (tag (n := n)) := by
  rintro ⟨b, i, _ | j⟩ ⟨c, k, _ | l⟩ <;> simp [tag, Fin.ext_iff]

private theorem numbering (n : ℕ) (E : Edges) :
    ∃ e : Vertex n ≃ Fin (output n E).1, ∀ v, (tag v, (e v).val) ∈ (labels n).zipIdx := by
  have mem (v : Vertex n) : tag v ∈ labels n := by
    rcases v with ⟨b, i, _ | j⟩ <;> cases b <;> simp [tag, labels, i.isLt]
  let f : Vertex n → Fin (output n E).1 := fun v =>
    ⟨(labels n).idxOf (tag v), by simpa [output] using List.idxOf_lt_length_iff.mpr (mem v)⟩
  have spec (v) : (tag v, (f v).val) ∈ (labels n).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨List.idxOf_lt_length_iff.mpr (mem v), List.getElem_idxOf _⟩
  have inj : Function.Injective f := by
    intro x y h
    have hx := List.mem_zipIdx_iff_getElem?.mp (spec x)
    rw [h] at hx
    exact tag_inj (Option.some.inj (hx.symm.trans (List.mem_zipIdx_iff_getElem?.mp (spec y))))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩), spec⟩
  simp [Vertex, Key, output, labels, List.length_flatMap, Function.comp_def]
  ring

private theorem mem_emit {a b : Entry} {p : ℕ × ℕ} : p ∈ emit E a b ↔
    (a.1.1 = true ∧ (if b.1.1 then a.2 < b.2
      else meets E a.1.2.1 a.1.2.2 b.1.2.1 b.1.2.2)) ∧ p = (a.2, b.2) := by
  unfold emit
  split <;> simp_all

private theorem edges_nodup (n : ℕ) (E : Edges) : (output n E).2.Nodup := by
  have hidx {i j : Fin (labels n).zipIdx.length} (h : i < j) :
      ((labels n).zipIdx.get i).2 ≠ ((labels n).zipIdx.get j).2 := by
    simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add]
    exact (show i.val < j.val from h).ne
  change ((labels n).zipIdx.flatMap fun a => (labels n).zipIdx.flatMap (emit E a)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun a _ => List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩, ?_⟩
  · classical
    have one (p : Prop) [Decidable p] : (if p then [(a.2, b.2)] else []).Nodup := by
      split <;> simp
    exact one _
  · rw [List.pairwise_iff_get]
    intro i j hij p hi hj
    exact hidx hij (Prod.mk.inj ((mem_emit.mp hi).2.symm.trans (mem_emit.mp hj).2)).2
  · rw [List.pairwise_iff_get]
    intro i j hij p hi hj
    obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp hi
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hj
    exact hidx hij (congrArg Prod.fst ((mem_emit.mp ha).2.symm.trans (mem_emit.mp hb).2))

private theorem output_spec (hn : 0 < n) (E : Edges) :
    HamiltonianCycleUndirected.WellFormed (output n E) ∧ Model (output n E) n E := by
  obtain ⟨e, he⟩ := numbering n E
  have mem (x y : Vertex n) : ((e x).val, (e y).val) ∈ (output n E).2 ↔
      x.1 = true ∧ (if y.1 then (e x).val < (e y).val else touch E x.2 y.2) := by
    have aux {z : Vertex n} {a : Entry} (ha : a ∈ (labels n).zipIdx)
        (hz : (e z).val = a.2) : a = (tag z, (e z).val) := by
      have h := List.mem_zipIdx_iff_getElem?.mp (he z)
      change (labels n)[(e z).val]? = _ at h
      rw [hz] at h
      exact Prod.ext (Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp ha).symm.trans h)) hz.symm
    have eq : meets E (tag x).2.1 (tag x).2.2 (tag y).2.1 (tag y).2.2 ↔ touch E x.2 y.2 := by
      rcases x with ⟨_, i, _ | k⟩ <;> rcases y with ⟨_, j, _ | l⟩ <;>
        simp [tag, meets, touch, Fin.ext_iff]
    constructor
    · intro h
      obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hb
      obtain ⟨hc, hp⟩ := mem_emit.mp h
      rw [aux ha (Prod.mk.inj hp).1, aux hb (Prod.mk.inj hp).2] at hc
      simpa only [eq, show (tag x).1 = x.1 from rfl, show (tag y).1 = y.1 from rfl] using hc
    · intro h
      refine List.mem_flatMap.mpr ⟨_, he x, List.mem_flatMap.mpr ⟨_, he y, mem_emit.mpr ⟨?_, rfl⟩⟩⟩
      simpa only [eq, show (tag x).1 = x.1 from rfl, show (tag y).1 = y.1 from rfl] using h
  constructor
  · refine ⟨Nat.zero_lt_of_lt (e (false, ⟨0, hn⟩, none)).isLt, edges_nodup n E, ?_⟩
    rintro ⟨u, v⟩ huv
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp huv
    obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hrow
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_emit.mp hp).2
    have bound {a : Entry} (h : a ∈ (labels n).zipIdx) : a.2 < (output n E).1 := by
      simpa [output] using (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)).choose
    obtain ⟨x, hx⟩ := e.surjective ⟨_, bound ha⟩
    obtain ⟨y, hy⟩ := e.surjective ⟨_, bound hb⟩
    refine ⟨bound ha, bound hb, ?_⟩
    have h := mem x y
    have h' := mem y x
    rw [hx, hy] at h h'
    simp only at h h' ⊢
    obtain ⟨tx, hxy⟩ := h.mp huv
    constructor
    · intro hab
      have := e.injective (hx.trans ((Fin.ext hab).trans hy.symm))
      subst y
      simp [tx, hab] at hxy
    · intro hrev
      obtain ⟨ty, hyx⟩ := h'.mp hrev
      simp [tx, ty] at hxy hyx
      omega
  · refine ⟨e, ?_, ?_, ?_⟩ <;> intro a b <;>
      simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj, mem, ne_eq, Equiv.apply_eq_iff_eq,
        Prod.mk.injEq, Bool.false_eq_true, false_and, true_and, or_false, ite_true, ite_false]
    · simp
    · exact ⟨fun h => h.1, fun h => ⟨h, lt_or_gt_of_ne (fun heq =>
        h (congrArg Prod.snd (e.injective (Fin.ext heq))))⟩⟩
    · simp

/-! ## A directed path representation

The centre is `none`; the slot vertices lie on inward arms and each gate is an outward leaf.
-/

open MetaMathlibExt.TreewidthDuality

private abbrev Node (n : ℕ) := Option (Key n)

private def up : Node n → Node n
  | some (i, some k) => if h : k.val = 0 then none else some (i, some ⟨k.val - 1, by omega⟩)
  | _ => none

private def dist : Node n → ℕ
  | none => 0
  | some (_, none) => 1
  | some (_, some k) => k.val + 1

private def level : Node n → ℤ
  | none => 0
  | some (_, none) => 1
  | some (_, some k) => -(k.val : ℤ) - 1

private def host (n : ℕ) : ParentTree where
  Node := Node n
  root := none
  parent := up
  depth := dist
  fixed := rfl
  down := by
    rintro (_ | ⟨i, _ | k⟩) h
    · contradiction
    · exact Nat.zero_lt_one
    · by_cases hk : k.val = 0 <;> simp [dist, up, hk]
      omega

private def earlier (x y : Node n) := level x < level y ∨
  (level x = level y ∧ Fintype.equivFin (Node n) x < Fintype.equivFin (Node n) y)

private def along (x y : Node n) := (host n).graph.Adj x y ∧ earlier x y

private theorem oriented (n : ℕ) : (host n).graph.IsOrientation (along (n := n)) := by
  refine ⟨fun _ _ h => h.1, fun x y h => ?_⟩
  let f := Fintype.equivFin (Node n)
  have hne : f x ≠ f y := f.injective.ne h.ne
  have hlt : earlier (n := n) x y ∨ earlier (n := n) y x := by
    rcases lt_trichotomy (level x) (level y) with hh | hh | hh
    · exact .inl (.inl hh)
    · rcases lt_or_gt_of_ne hne with hxy | hxy
      · exact .inl (.inr ⟨hh, hxy⟩)
      · exact .inr (.inr ⟨hh.symm, hxy⟩)
    · exact .inr (.inl hh)
  have asym {a b : Node n} (hab : earlier a b) (hba : earlier b a) : False := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩ <;> omega
  exact hlt.elim (fun h' => .inl ⟨⟨h, h'⟩, fun t => asym h' t.2⟩)
    (fun h' => .inr ⟨⟨h.symm, h'⟩, fun t => asym h' t.2⟩)

private theorem lower_parent (x y : Node n) (hp : up x = y) (hl : level x < level y) :
    along x y := by
  subst y
  have hx : x ≠ none := by intro h; subst x; exact lt_irrefl (level (n := n) none) hl
  exact ⟨(host n).adj_parent hx, Or.inl hl⟩

private def arm (i : Fin n) := ((List.finRange n).map (fun k => some (i, some k))).reverse

private def route (E : Edges) : Vertex n → List (Node n)
  | (false, a) => [some a]
  | (true, i, none) => [some (i, some ⟨0, Nat.zero_lt_of_lt i.isLt⟩), none, some (i, none)]
  | (true, i, some j) => arm i ++ none :: (if (i.val, j.val) ∈ E then [some (j, none)] else [])

private theorem arm_chain (i : Fin n) : (arm i ++ [none]).IsChain along := by
  have h : ((List.finRange n).map (fun k => some (i, some k))).IsChain
      (fun x y => along y x) := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro k hk
    simp only [List.getElem_finRange]
    apply lower_parent
    · simp [up]
    · simp [level]
  obtain _ | m := n
  · exact Fin.elim0 i
  rw [← List.isChain_reverse, List.reverse_append, arm, List.reverse_reverse,
    List.reverse_singleton, List.singleton_append, List.finRange_succ, List.map_cons,
    List.isChain_cons_cons]
  rw [List.finRange_succ, List.map_cons] at h
  exact ⟨lower_parent _ _ (by simp [up]) (by simp [level]), h⟩

private theorem leaf_edge (i : Fin n) : along none (some (i, none)) :=
  ⟨((host n).adj_parent (t := some (i, none)) (by simp [host])).symm, .inl (by simp [level])⟩

private theorem route_spec (E : Edges) (v : Vertex n) :
    route E v ≠ [] ∧ (route E v).Nodup ∧ (route E v).IsChain along := by
  have hd (i : Fin n) : (arm i).Nodup := by
    apply List.nodup_reverse.mpr
    exact (List.nodup_finRange _).map (by intro x y h; simpa using h)
  rcases v with ⟨_ | _, i, k⟩
  · simp [route]
  cases k with
  | none =>
    have h : along (some (i, some ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) none :=
      lower_parent _ _ (by simp [up]) (by simp [level])
    simp [route, List.isChain_cons_cons, h, leaf_edge]
  | some j =>
    have notin : none ∉ arm i := by simp [arm]
    have leaf : some (j, none) ∉ arm i := by simp [arm]
    have h := arm_chain i
    have hnod : (arm i ++ [none]).Nodup := by rw [List.nodup_append_comm]; simp [hd, notin]
    by_cases hij : (i.val, j.val) ∈ E
    · simp only [route, hij, ite_true]
      rw [← List.singleton_append (x := none), ← List.append_assoc]
      refine ⟨by simp, by rw [List.nodup_append_comm]; simp [hnod, leaf], ?_⟩
      apply h.append (List.isChain_singleton _)
      simpa using leaf_edge j
    · simpa only [route, hij, ite_false] using
        (show (arm i ++ [none]) ≠ [] ∧ (arm i ++ [none]).Nodup ∧
          (arm i ++ [none]).IsChain along from ⟨by simp, hnod, h⟩)

private theorem route_touch (E : Edges) (a b : Key n) :
    some b ∈ route E (true, a) ↔ touch E a b := by
  rcases a with ⟨i, _ | k⟩ <;> rcases b with ⟨j, _ | l⟩ <;>
    simp [route, arm, touch, Fin.ext_iff] <;> grind

private theorem route_meet (hm : Model g n E) :
    ∃ L : Fin g.1 → List (Node n), (∀ x, L x ≠ [] ∧ (L x).Nodup ∧ (L x).IsChain along) ∧
      ∀ x y, x ≠ y → ((Graph g).Adj x y ↔ ∃ z, z ∈ L x ∧ z ∈ L y) := by
  obtain ⟨e, hi, hc, ht⟩ := hm
  have mem (a : Key n) : none ∈ route E (true, a) := by
    rcases a with ⟨i, _ | j⟩ <;> simp [route]
  refine ⟨fun x => route E (e.symm x), fun x => route_spec _ _, fun x y => ?_⟩
  obtain ⟨⟨b, a⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective y
  simp only [e.symm_apply_apply]
  intro h
  cases b <;> cases c
  · have hne : a ≠ d := by simpa using h
    simp [hi, route, hne]
  · rw [SimpleGraph.adj_comm, ht, ← route_touch]
    change _ ↔ ∃ z, z ∈ [some a] ∧ _
    simp
  · rw [ht, ← route_touch]
    change _ ↔ ∃ z, _ ∧ z ∈ [some d]
    simp
  · exact iff_of_true ((hc _ _).mpr (by simpa using h)) ⟨none, mem _, mem _⟩

private theorem chain_walk {α : Type} {T : SimpleGraph α} {D : α → α → Prop}
    (hd : T.IsOrientation D) {l : List α} (hne : l ≠ []) (hc : l.IsChain D) :
    ∃ (a b : α) (p : T.Walk a b), p.support = l ∧ ∀ d ∈ p.darts, D d.fst d.snd := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    induction xs generalizing x with
    | nil => exact ⟨x, x, .nil, rfl, by simp⟩
    | cons y ys ih =>
      obtain ⟨hxy, hy⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨a, b, p, hp, hD⟩ := ih (x := y) (by simp) hy
      have hay : a = y := by cases p <;> simp at hp <;> simp_all
      subst a
      refine ⟨x, b, .cons (hd.1 _ _ hxy) p, by simp [hp], ?_⟩
      simpa only [SimpleGraph.Walk.darts_cons, List.forall_mem_cons] using And.intro hxy hD

private theorem tree_model (hm : Model g n E) : IsDirectedPathGraph (Graph g) := by
  obtain ⟨L, hL, hint⟩ := route_meet hm
  let m := Fintype.card (Node n)
  let f : Node n ≃ Fin m := Fintype.equivFin _
  let T := (host n).graph.comap f.symm
  let D (x y : Fin m) := along (n := n) (f.symm x) (f.symm y)
  have ho : T.IsOrientation D :=
    ⟨fun _ _ h => h.1, fun _ _ h => (oriented n).2 _ _ h⟩
  refine ⟨m, T, D, (SimpleGraph.Iso.comap f.symm (host n).graph).isTree_iff.mpr (host n).isTree,
    ho, fun x => ((L x).map f).toFinset, fun x => ?_, fun x y hxy => ?_⟩
  · obtain ⟨hne, hnd, hc⟩ := hL x
    have hc' : ((L x).map f).IsChain D := by simpa [List.isChain_map, D] using hc
    obtain ⟨a, b, p, hp, hD⟩ := chain_walk ho (by simpa using hne) hc'
    exact ⟨a, b, p, by rw [SimpleGraph.Walk.isPath_def, hp]; exact hnd.map f.injective,
      hD, by rw [hp]⟩
  · rw [hint x y hxy]
    simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨z, hx, hy⟩
      exact ⟨f z, ⟨z, hx, rfl⟩, z, hy, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, h⟩
      exact ⟨u, hu, f.injective h ▸ hv⟩

/-! ## From a directed path to a Hamiltonian circuit -/

private abbrev gate (i : Fin n) : Vertex n := (false, i, none)
private abbrev link (i : Fin n) : Vertex n := (true, i, none)
private abbrev slot (i k : Fin n) : Vertex n := (false, i, some k)
private abbrev port (i j : Fin n) : Vertex n := (true, i, some j)

private def arc (E : Edges) (i j : Fin n) : Prop := (i.val, j.val) ∈ E

private def Joins (R : Vertex n → Vertex n → Prop) (E : Edges) : Prop :=
  ∀ a b, touch E a b → R (true, a) (false, b) ∧ R (false, b) (true, a)

private def row (i : Fin n) (f : Equiv.Perm (Fin n)) (ks : List (Fin n)) :=
  ks.flatMap fun k => [slot i k, port i (f k)]

private theorem row_chain {R : Vertex n → Vertex n → Prop} (hr : Joins R E)
    (i : Fin n) (f : Equiv.Perm (Fin n)) (ks : List (Fin n)) :
    (row i f ks).IsChain R := by
  induction ks with
  | nil => simp [row]
  | cons k ks ih =>
    change (slot i k :: port i (f k) :: row i f ks).IsChain R
    refine List.isChain_cons_cons.mpr ⟨(hr (i, some (f k)) (i, some k) rfl).2, ?_⟩
    cases ks with
    | nil => simp [row]
    | cons l ls =>
      exact List.isChain_cons_cons.mpr ⟨(hr (i, some (f k)) (i, some l) rfl).1, ih⟩

private theorem row_length (i : Fin n) (f : Equiv.Perm (Fin n)) (ks : List (Fin n)) :
    (row i f ks).length = 2 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (slot i k :: port i (f k) :: row i f ks).length = _
    simp only [List.length_cons, ih]; omega

private theorem segment {R : Vertex n → Vertex n → Prop} (hr : Joins R E)
    (i j : Fin n) (hij : arc E i j) :
    ∃ w : List (Vertex n), w.head? = some (gate i) ∧ w.length = 2 * (n + 1) ∧
      (∀ b k, (b, i, k) ∈ w) ∧ (w ++ [gate j]).IsChain R := by
  obtain _ | m := n
  · exact Fin.elim0 i
  let f := Equiv.swap (Fin.last m) j
  let w := row i f (List.finRange (m + 1))
  refine ⟨gate i :: link i :: w, rfl, ?_, ?_, ?_⟩
  · simp only [w, List.length_cons, row_length, List.length_finRange]; omega
  · rintro b (_ | k)
    · cases b <;> simp [gate, link]
    · cases b
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, by simp [slot]⟩))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨f.symm k, List.mem_finRange _, by simp [port]⟩))
  · have head : w.head? = some (slot i 0) := by simp [w, row, List.finRange_succ]
    have last : w.getLast? = some (port i j) := by
      simp [w, row, List.finRange_succ_last, List.getLast?_append, f]
    have hw : ([gate i, link i] ++ w).IsChain R := by
      refine (List.isChain_pair.mpr (hr (i, none) (i, none) rfl).2).append
        (row_chain hr _ _ _) ?_
      rw [head]
      simpa using (hr (i, none) (i, some 0) ⟨rfl, rfl⟩).1
    change (([gate i, link i] ++ w) ++ [gate j]).IsChain R
    apply hw.append (List.isChain_singleton _)
    rw [List.getLast?_append, last]
    simpa using (hr (i, some j) (j, none) ⟨rfl, hij⟩).1

private theorem assemble {R : Vertex n → Vertex n → Prop} (hr : Joins R E)
    (s : Fin n) (xs : List (Fin n)) (hc : (xs ++ [s]).IsChain (arc E)) :
    ∃ L : List (Vertex n), (L ++ [gate s]).head? = (xs ++ [s]).head?.map gate ∧
      L.length = 2 * (n + 1) * xs.length ∧ (∀ i ∈ xs, ∀ b k, (b, i, k) ∈ L) ∧
      (L ++ [gate s]).IsChain R := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons i xs ih =>
    obtain ⟨L, hh, hl, hm, ha⟩ := ih hc.tail
    have hne : xs ++ [s] ≠ [] := by simp
    let j := (xs ++ [s]).head hne
    have hjs : (xs ++ [s]).head? = some j := List.head?_eq_some_head hne
    have hx : ∃ l, xs ++ [s] = j :: l := List.head?_eq_some_iff.mp hjs
    have hij : arc E i j := by
      obtain ⟨l, he⟩ := hx
      rw [List.cons_append, he] at hc
      exact (List.isChain_cons_cons.mp hc).1
    obtain ⟨w, hw, hlen, hcov, hchain⟩ := segment hr i j hij
    refine ⟨w ++ L, ?_, ?_, ?_, ?_⟩
    · simp [List.head?_append, hw]
    · simp only [List.length_append, hlen, hl, List.length_cons, Nat.mul_succ]
      omega
    · intro u hu b k
      rcases List.mem_cons.mp hu with rfl | h
      · exact List.mem_append_left _ (hcov b k)
      · exact List.mem_append_right _ (hm u h b k)
    · rw [List.append_assoc]
      obtain ⟨hwc, _, hend⟩ := List.isChain_append.mp hchain
      apply hwc.append ha
      rw [hh, hjs]
      exact hend

private theorem all_of_length {α : Type} [Fintype α] {l : List α}
    (hd : l.Nodup) (hl : l.length = Fintype.card α) (x : α) : x ∈ l := by
  classical
  have hall := l.toFinset.eq_univ_of_card ((List.toFinset_card_of_nodup hd).trans hl)
  exact List.mem_toFinset.mp (hall.symm ▸ Finset.mem_univ x)

private theorem unique_of_length {α : Type} [Fintype α] {l : List α}
    (hm : ∀ x, x ∈ l) (hl : l.length = Fintype.card α) : l.Nodup := by
  have sur : Function.Surjective l.get := fun x => List.mem_iff_get.mp (hm x)
  exact List.nodup_iff_injective_get.mpr ((Fintype.bijective_iff_surjective_and_card l.get).mpr
    ⟨sur, by simpa using hl⟩).1

private theorem expand {s t : ℕ} {es : Edges} {p : List ℕ}
    (hm : Model g n ((t, s) :: es)) (hp : IsHamPath n es s t p) :
    HamiltonianCycleUndirectedFeasible g := by
  obtain ⟨e, _, _, ht⟩ := hm
  obtain ⟨hd, hl, hb, hfirst, hlast, hchain⟩ := hp
  let q := p.pmap (fun i hi => (⟨i, hi⟩ : Fin n)) hb
  have heq : q.map Fin.val = p := by simp [q, List.map_pmap]
  have hlen : q.length = n := by simp [q, hl]
  have hnod : q.Nodup := List.Nodup.of_map Fin.val (by rwa [heq])
  have hmem := all_of_length hnod (by simp [hlen])
  have hs : s < n := hb _ (by obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp hfirst; simp)
  let a : Fin n := ⟨s, hs⟩
  have first : q.head? = some a := by
    rw [← heq, List.head?_map] at hfirst
    cases h : q.head? with
    | none => simp [h] at hfirst
    | some u =>
      rw [h, Option.map_some] at hfirst
      exact congrArg some (Fin.ext (Option.some.inj hfirst))
  have hc : (q ++ [a]).IsChain (arc ((t, s) :: es)) := by
    have hc' : (p ++ [s]).IsChain (fun i j => (i, j) ∈ (t, s) :: es) := by
      apply (hchain.imp (S := fun i j => (i, j) ∈ (t, s) :: es)
        (fun _ _ h => List.mem_cons_of_mem _ h.1)).append (List.isChain_singleton _)
      simp [hlast]
    rw [← heq, ← List.map_singleton (f := Fin.val) (a := a), ← List.map_append,
      List.isChain_map] at hc'
    exact hc'
  let R (u v : Vertex n) := (Graph g).Adj (e u) (e v)
  have hr : Joins R ((t, s) :: es) := fun i j h => ⟨(ht _ _).mpr h, ((ht _ _).mpr h).symm⟩
  obtain ⟨L, hh, hL, hcov, hpath⟩ := assemble hr a q hc
  have size : g.1 = 2 * (n * (n + 1)) := by
    simpa [Vertex, Key] using (Fintype.card_congr e).symm
  have h3 : 3 ≤ g.1 := by rw [size]; nlinarith
  have hcard : L.length = Fintype.card (Vertex n) := by
    rw [hL, hlen, Fintype.card_congr e, Fintype.card_fin, size]; ring
  have hall : ∀ v, v ∈ L := fun ⟨b, i, k⟩ => hcov i (hmem i) b k
  have hdL := unique_of_length hall hcard
  obtain _ | ⟨u, xs⟩ := L
  · simp [hlen] at hL; omega
  have hu : u = gate a := by simpa [List.head?_append, first] using hh
  subst u
  refine ⟨h3, SimpleGraph.IsHamiltonian.of_cyclic_list _
    (((gate a :: xs) ++ [gate a]).map e) (by simp) (by simp) (List.isChain_map e |>.mpr hpath)
    ?_ ?_ ?_⟩
  · change ((xs ++ [gate a]).map e).Nodup
    exact (List.nodup_append_comm.mp (show ([gate a] ++ xs).Nodup from hdL)).map e.injective
  · intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    change e v ∈ (xs ++ [gate a]).map e
    exact List.mem_map.mpr ⟨v, by simpa [or_comm] using hall v, rfl⟩
  · rw [Fintype.card_congr e, Fintype.card_fin] at hcard
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at *
    omega

/-! ## Contracting a Hamiltonian circuit to its gate visits -/

private def step {α : Type} (σ : Equiv.Perm α) (x y : α) := σ x = y

private theorem order_perm {α : Type} {R : α → α → Prop}
    (x : α) (xs : List α) (hd : (x :: xs).Nodup) (hm : ∀ a, a ∈ x :: xs)
    (hc : ((x :: xs) ++ [x]).IsChain R) (hl : 3 ≤ (x :: xs).length) :
    ∃ σ : Equiv.Perm α, ((x :: xs) ++ [x]).IsChain (step σ) ∧
      (∀ v, R v (σ v)) ∧ ∀ v, σ (σ v) ≠ v := by
  classical
  let _ := Fintype.ofList (x :: xs) hm
  let l := x :: xs
  let σ := l.formPerm
  have hn : l ≠ [] := by simp [l]
  have hstep : (l ++ [x]).IsChain (step σ) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.getElem_append_left (by omega : i < l.length)]
    by_cases h : i + 1 < l.length
    · rw [List.getElem_append_left h]
      exact List.formPerm_apply_lt_getElem l hd i h
    · rw [List.getElem_append_right (by omega : l.length ≤ i + 1)]
      simp only [show i + 1 - l.length = 0 by omega, List.getElem_cons_zero]
      have hlast : l[i] = l.getLast hn := by
        rw [List.getLast_eq_getElem]
        congr; omega
      rw [hlast]
      exact List.formPerm_apply_getLast x xs
  refine ⟨σ, hstep, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show v ∈ l from hm v)
    have h : i + 1 < (l ++ [x]).length := by simp; omega
    have he := List.isChain_iff_getElem.mp hstep i h
    have hr := List.isChain_iff_getElem.mp hc i h
    change R (l ++ [x])[i] (l ++ [x])[i + 1] at hr
    rw [List.getElem_append_left hi] at he hr
    exact (show σ l[i] = _ from he).symm ▸ hr
  · have hc' : σ.IsCycle := List.isCycle_formPerm (l := l) hd (by change 3 ≤ l.length at hl; omega)
    have hall : {v | σ v ≠ v} = (↑l.toFinset : Set α) := by
      have hsup := List.support_formPerm_of_nodup l hd (by
        intro a ha
        change 3 ≤ l.length at hl
        rw [ha] at hl; simp at hl)
      rw [← hsup]
      ext; simp [σ]
    have hcyc := hc'.isCycleOn
    rw [hall] at hcyc
    have hdvd := (hcyc.pow_apply_eq (a := v) (List.mem_toFinset.mpr (hm v)) (n := 2)).mp
      (by simpa [sq, Equiv.Perm.mul_apply] using hv)
    rw [List.toFinset_card_of_nodup hd] at hdvd
    exact (Nat.not_succ_le_self 2) (hl.trans (Nat.le_of_dvd (by decide) hdvd))

private theorem tour_of_cycle (e : Vertex n ≃ Fin g.1) (x : Vertex n)
    (hf : HamiltonianCycleUndirectedFeasible g) :
    ∃ (σ : Equiv.Perm (Vertex n)) (xs : List (Vertex n)),
      (x :: xs).Nodup ∧ (∀ v, v ∈ x :: xs) ∧ ((x :: xs) ++ [x]).IsChain (step σ) ∧
      (∀ v, (Graph g).Adj (e v) (e (σ v))) ∧ ∀ v, σ (σ v) ≠ v := by
  obtain ⟨h3, hh⟩ := hf
  have : Nontrivial (Fin g.1) := by
    exact Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨p, hp⟩ := hh.exists_isHamiltonianCycle (e x)
  have hdrop := hp.isHamiltonian_dropLast
  let xs := p.dropLast.support.tail.map e.symm
  have hL : x :: xs = p.dropLast.support.map e.symm := by
    have h := congrArg (List.map e.symm) p.dropLast.cons_tail_support
    simpa only [List.map_cons, Equiv.symm_apply_apply] using h
  have hd : (x :: xs).Nodup := hL.symm ▸ hdrop.isPath.support_nodup.map e.symm.injective
  have hm (v) : v ∈ x :: xs := by
    rw [hL]; exact List.mem_map.mpr ⟨e v, hdrop.mem_support _, e.symm_apply_apply v⟩
  have hl : 3 ≤ (x :: xs).length := by
    rwa [hL, List.length_map, hdrop.length_support, Fintype.card_fin]
  have hc : ((x :: xs) ++ [x]).IsChain (fun u v => (Graph g).Adj (e u) (e v)) := by
    rw [← List.isChain_map e, hL, List.map_append, List.map_map]
    have he : e ∘ e.symm = id := by ext; simp
    rw [he, List.map_id, List.map_singleton, SimpleGraph.Walk.support_dropLast hp.isCycle.not_nil]
    have heq := List.dropLast_append_getLast p.support_ne_nil
    rw [p.getLast_support] at heq
    rw [heq]
    exact p.isChain_adj_support
  obtain ⟨σ, hσ, ha, hne⟩ := order_perm x xs hd hm hc hl
  exact ⟨σ, xs, hd, hm, hσ, ha, hne⟩

private structure Alternating (E : Edges) (σ : Equiv.Perm (Vertex n)) : Prop where
  enter : ∀ a, ∃ b, σ (false, a) = (true, b) ∧ touch E b a
  leave : ∀ b, ∃ a, σ (true, b) = (false, a) ∧ touch E b a
  apart : ∀ v, σ (σ v) ≠ v

private theorem alternate {σ : Equiv.Perm (Vertex n)} (e : Vertex n ≃ Fin g.1)
    (hi : ∀ a b, ¬(Graph g).Adj (e (false, a)) (e (false, b)))
    (ht : ∀ a b, (Graph g).Adj (e (true, a)) (e (false, b)) ↔ touch E a b)
    (ha : ∀ v, (Graph g).Adj (e v) (e (σ v))) (hne : ∀ v, σ (σ v) ≠ v) :
    Alternating E σ := by
  have h (a : Key n) : ∃ b, σ (false, a) = (true, b) ∧ touch E b a := by
    have he := (ha (false, a)).symm
    rcases hb : σ (false, a) with ⟨_ | _, b⟩ <;> rw [hb] at he
    · exact False.elim (hi _ _ he)
    · exact ⟨b, rfl, (ht _ _).mp he⟩
  refine ⟨h, ?_, hne⟩
  choose f hf _ using h
  have hinj : Function.Injective f := by
    intro i j hij
    exact (Prod.mk.inj (σ.injective (by rw [hf, hf, hij]))).2
  intro b
  have he := ha (true, b)
  rcases hh : σ (true, b) with ⟨_ | _, a⟩ <;> rw [hh] at he
  · exact ⟨a, rfl, (ht _ _).mp he⟩
  · obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hinj a
    have := σ.injective (hh.trans (hf i).symm)
    simp at this

variable {σ : Equiv.Perm (Vertex n)}

private theorem Alternating.inv (h : Alternating E σ) : Alternating E σ.symm := by
  constructor
  · intro a
    rcases hx : σ.symm (false, a) with ⟨b, k⟩
    have hh := σ.apply_symm_apply (false, a)
    rw [hx] at hh
    cases b
    · obtain ⟨_, h', _⟩ := h.enter k
      simp [hh] at h'
    · obtain ⟨d, h', ht⟩ := h.leave k
      obtain rfl := (Prod.mk.inj (h'.symm.trans hh)).2
      exact ⟨k, rfl, ht⟩
  · intro a
    rcases hx : σ.symm (true, a) with ⟨b, k⟩
    have hh := σ.apply_symm_apply (true, a)
    rw [hx] at hh
    cases b
    · obtain ⟨d, h', ht⟩ := h.enter k
      obtain rfl := (Prod.mk.inj (h'.symm.trans hh)).2
      exact ⟨k, rfl, ht⟩
    · obtain ⟨_, h', _⟩ := h.leave k
      simp [hh] at h'
  · intro v hv
    apply h.apart v
    simpa using (congrArg (fun x => σ (σ x)) hv).symm

private theorem Alternating.forced (h : Alternating E σ) (i : Fin n) :
    σ (gate i) = link i ∨ σ (link i) = gate i := by
  obtain ⟨⟨j, k⟩, ha, hta⟩ := h.leave (i, none)
  obtain ⟨⟨l, m⟩, hb, htb⟩ := h.inv.leave (i, none)
  cases k with
  | none => exact .inr (by simpa [show i = j from hta] using ha)
  | some k =>
    cases m with
    | none => exact .inl (by simpa [show i = l from htb] using (σ.symm_apply_eq.mp hb).symm)
    | some m =>
      obtain ⟨rfl, hk⟩ := (show i = j ∧ k.val = 0 from hta)
      obtain ⟨rfl, hm⟩ := (show i = l ∧ m.val = 0 from htb)
      have he : k = m := Fin.ext (hk.trans hm.symm)
      subst m
      exact False.elim (h.apart (link i) (by rw [ha]; exact (σ.symm_apply_eq.mp hb).symm))

private def readGate : Vertex n → Option (Fin n)
  | (false, i, none) => some i
  | _ => none

private theorem readGate_iff {x : Vertex n} {i : Fin n} : readGate x = some i ↔ x = gate i := by
  rcases x with ⟨_ | _, a, _ | b⟩ <;> simp [readGate, gate]

private theorem advance (h : Alternating E σ) {x y : Vertex n} (hx : σ (gate x.2.1) = link x.2.1)
    (hxy : step σ x y) : σ (gate y.2.1) = link y.2.1 ∧
    ((readGate y = none ∧ x.2.1 = y.2.1) ∨
      (readGate y = some y.2.1 ∧ arc E x.2.1 y.2.1)) := by
  unfold step at hxy
  subst y
  rcases x with ⟨_ | _, i, _ | k⟩
  · change σ (gate i) = link i at hx
    rw [show σ (false, i, none) = link i from hx]
    exact ⟨hx, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨j, _ | l⟩, he, ht⟩ := h.enter (i, some k)
    · obtain ⟨rfl, _⟩ := (show j = i ∧ k.val = 0 from ht)
      have := σ.injective (he.trans hx.symm)
      simp [gate] at this
    · obtain rfl := (show j = i from ht)
      rw [he]
      exact ⟨hx, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨j, _ | l⟩, he, ht⟩ := h.leave (i, none)
    · obtain rfl := (show i = j from ht)
      exact False.elim (h.apart (gate i) (by rw [hx]; exact he))
    · obtain ⟨rfl, _⟩ := (show i = j ∧ l.val = 0 from ht)
      rw [he]
      exact ⟨hx, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨j, _ | l⟩, he, ht⟩ := h.leave (i, some k)
    · have hj := (h.forced j).resolve_right fun hh => by
        have := σ.injective (he.trans hh.symm)
        simp [link] at this
      rw [he]
      exact ⟨hj, .inr ⟨rfl, ht.2⟩⟩
    · obtain rfl := (show i = j from ht)
      rw [he]
      exact ⟨hx, .inl ⟨rfl, rfl⟩⟩

private theorem read_chain (h : Alternating E σ) (s : Fin n) (x : Vertex n)
    (xs : List (Vertex n)) (hx : σ (gate x.2.1) = link x.2.1)
    (hc : ((x :: xs) ++ [gate s]).IsChain (step σ)) :
    ((x.2.1 :: xs.filterMap readGate) ++ [s]).IsChain (arc E) := by
  induction xs generalizing x with
  | nil =>
    have hstep := (advance h hx (List.isChain_pair.mp hc)).2
    exact List.isChain_pair.mpr (hstep.resolve_left (by simp [readGate])).2
  | cons y ys ih =>
    obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hy, hr⟩ := advance h hx hxy
    have ht := ih y hy hc
    rcases hr with ⟨hn, he⟩ | ⟨hs, he⟩
    · simpa [List.filterMap_cons, hn, he] using ht
    · simp only [List.filterMap_cons, hs, List.cons_append, List.isChain_cons_cons]
      exact ⟨he, ht⟩

private theorem cut {t : ℕ} {es : Edges} (a : Fin n) (ht : t < n)
    (he : ∀ v, (t, v) ∉ es) (ys : List (Fin n)) (hd : (a :: ys).Nodup)
    (hm : ∀ v, v ∈ a :: ys) (hc : (a :: ys).IsChain (arc ((t, a.val) :: es))) :
    ∃ p, IsHamPath n es a.val t p := by
  let l := a :: ys
  have hl : l.length = n := by
    have hp : l.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hd (List.nodup_finRange _)).mpr
        fun v => iff_of_true (hm v) (List.mem_finRange v)
    exact hp.length_eq.trans List.length_finRange
  have hadj : l.IsChain (fun i j => Path.arc n es i.val j.val) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    refine ⟨?_, (l[i]).isLt, (l[i+1]).isLt⟩
    have h := List.isChain_iff_getElem.mp hc i hi
    rcases List.mem_cons.mp h with heq | hmem
    · have hj : l[i+1] = a := Fin.ext (Prod.mk.inj heq).2
      have hj' : (⟨i+1, hi⟩ : Fin l.length) = ⟨0, by simp [l]⟩ :=
        (List.nodup_iff_injective_get.mp hd) hj
      have := congrArg Fin.val hj'
      simp at this
    · exact hmem
  refine ⟨l.map Fin.val, hd.map Fin.val_injective, by simp [hl], ?_, rfl, ?_,
    (List.isChain_map _).mpr hadj⟩
  · intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp (show (⟨t, ht⟩ : Fin n) ∈ l from hm _)
    have hlast : ¬i + 1 < l.length := by
      intro h
      have had := (List.isChain_iff_getElem.mp hadj i h).1
      rw [hi'] at had
      exact he _ had
    rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (by simp [l]),
      List.getLast_eq_getElem]
    have heq : l[l.length - 1] = l[i] := by congr; omega
    rw [heq, hi']
    rfl

private theorem contract_order (a : Fin n) {t : ℕ} {es : Edges} (ht : t < n)
    (he : ∀ v, (t, v) ∉ es) (h : Alternating ((t, a.val) :: es) σ)
    (ha : σ (gate a) = link a) (xs : List (Vertex n)) (hd : (gate a :: xs).Nodup)
    (hm : ∀ v, v ∈ gate a :: xs) (hc : ((gate a :: xs) ++ [gate a]).IsChain (step σ)) :
    ∃ p, IsHamPath n es a.val t p := by
  have hs := read_chain h a (gate a) xs ha hc
  have heq : (gate a :: xs).filterMap readGate = a :: xs.filterMap readGate := rfl
  apply cut a ht he (xs.filterMap readGate) _ _ (List.isChain_append.mp hs).1
  · rw [← heq]
    exact hd.filterMap (fun x y b hx hy =>
      (readGate_iff.mp hx).trans (readGate_iff.mp hy).symm)
  · intro v
    rw [← heq]
    exact List.mem_filterMap.mpr ⟨gate v, hm _, rfl⟩

private theorem contract {s t : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (he : ∀ v, (t, v) ∉ es) (hm : Model g n ((t, s) :: es))
    (hf : HamiltonianCycleUndirectedFeasible g) : ∃ p, IsHamPath n es s t p := by
  let a : Fin n := ⟨s, hs⟩
  obtain ⟨e, hi, _, htch⟩ := hm
  obtain ⟨σ, xs, hd, hmem, hc, hadj, hne⟩ := tour_of_cycle e (gate a) hf
  have h := alternate e hi htch hadj hne
  rcases h.forced a with hforward | hback
  · exact contract_order a ht he h hforward xs hd hmem hc
  · apply contract_order a ht he h.inv (σ.symm_apply_eq.mpr hback.symm) xs.reverse
    · simpa using hd
    · intro v; simpa using hmem v
    · have hr : ((gate a :: xs) ++ [gate a]).reverse.IsChain (step σ.symm) := by
        rw [List.isChain_reverse]
        exact hc.imp fun _ _ huv => σ.symm_apply_eq.mpr (Eq.symm huv)
      simpa using hr

/-! ## Polynomial time on the unary PATH input and binary edge-list output -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem poly_labels : PolyRaw (fun s : Bits => labels s.length) := by
  have hr : PolyRaw (fun s : Bits => List.range s.length) := PolyRaw.rangeLength
  have hk := PolyRaw.cons (PolyRaw.const 0)
    (hr.listMap (f := fun _ k => Nat.succ k) (PolyRaw.snd.comp PolyRaw.succ))
  refine PolyRaw.listFlatMap (h := fun _ : Bits => [false, true])
    (f := fun s b => (List.range s.length).flatMap fun i =>
      (0 :: (List.range s.length).map Nat.succ).map fun k => (b, i, k)) (PolyRaw.const _) ?_
  refine PolyRaw.listFlatMap (h := fun p : Bits × Bool => List.range p.1.length)
    (f := fun p i => (0 :: (List.range p.1.length).map Nat.succ).map fun k => (p.2, i, k))
    (PolyRaw.fst.comp hr) ?_
  exact PolyRaw.listMap (h := fun p : (Bits × Bool) × ℕ =>
    0 :: (List.range p.1.1.length).map Nat.succ) (f := fun p k => (p.1.2, p.2, k))
    ((PolyRaw.fst.comp PolyRaw.fst).comp hk)
    (((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd).pair
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

section Tests

variable {α : Type} [BitstringEncoding α]

private theorem eq_test {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => decide (i x = j x)) := (hi.pair hj).comp PolyRaw.natEq

private theorem edge_test {i j : α → ℕ} {es : α → Edges}
    (hi : PolyRaw i) (hj : PolyRaw j) (he : PolyRaw es) :
    PolyRaw (fun x => decide ((i x, j x) ∈ es x)) := by
  let piece (x : α) (p : ℕ × ℕ) :=
    if decide (i x = p.1) && decide (j x = p.2) then [true] else []
  have hp : PolyRaw (fun z : α × (ℕ × ℕ) => piece z.1 z.2) := PolyRaw.ite
    (PolyRaw.boolOp (· && ·) (eq_test (PolyRaw.fst.comp hi) (PolyRaw.snd.comp PolyRaw.fst))
      (eq_test (PolyRaw.fst.comp hj) (PolyRaw.snd.comp PolyRaw.snd)))
    (PolyRaw.const _) PolyRaw.nil
  have h := (PolyRaw.const 0 |>.pair ((he.listFlatMap (f := piece) hp).comp PolyRaw.length)).comp
    PolyRaw.natLt
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff]
  have hmem : (es x).flatMap (piece x) ≠ [] ↔ ∃ a, a ∈ (es x).flatMap (piece x) :=
    by cases (es x).flatMap (piece x) <;> simp
  rw [hmem]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨⟨u, v⟩, huv, hm⟩ := List.mem_flatMap.mp ha
    simp [piece] at hm
    grind
  · intro hm
    exact ⟨true, List.mem_flatMap.mpr ⟨_, hm, by simp [piece]⟩⟩

private theorem poly_emit {a b : α → Entry} {es : α → Edges}
    (ha : PolyRaw a) (hb : PolyRaw b) (he : PolyRaw es) :
    PolyRaw (fun x => emit (es x) (a x) (b x)) := by
  have ai := ((ha.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst
  have ak := ((ha.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.snd
  have bj := ((hb.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst
  have bl := ((hb.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.snd
  have hij := eq_test ai bj
  have h0 := eq_test bl (PolyRaw.const 0)
  have htest := PolyRaw.ite (eq_test ak (PolyRaw.const 0))
    (PolyRaw.boolOp (· && ·) hij (PolyRaw.boolOp (· || ·) h0 (eq_test bl (PolyRaw.const 1))))
    (PolyRaw.ite h0 (PolyRaw.boolOp (· && ·) (eq_test ak (bj.comp PolyRaw.succ))
      (edge_test ai bj he)) hij)
  have hp := (ha.comp PolyRaw.snd).pair (hb.comp PolyRaw.snd)
  have hq := PolyRaw.boolOp (· && ·) ((ha.comp PolyRaw.fst).comp PolyRaw.fst)
    (PolyRaw.ite ((hb.comp PolyRaw.fst).comp PolyRaw.fst) (hp.comp PolyRaw.natLt) htest)
  refine (PolyRaw.ite hq hp.singleton PolyRaw.nil).congr fun x => ?_
  have hite (p : Prop) [Decidable p] (u v : Bool) :
      ((if p then u else v) = true) = (if p then u = true else v = true) := by split <;> rfl
  simp only [emit, meets, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hite]
  congr 1

end Tests

private abbrev Data := Bits × Edges

private theorem poly_graph : PolyRaw (fun p : Data => output p.1.length p.2) := by
  let L (p : Data) := (labels p.1.length).zipIdx
  have hl : PolyRaw L := (PolyRaw.fst.comp poly_labels).comp PolyRaw.zipIdx
  have inner : PolyRaw (fun z : (Data × Entry) × Entry => emit z.1.1.2 z.1.2 z.2) :=
    poly_emit (a := fun z : (Data × Entry) × Entry => z.1.2) (b := fun z => z.2)
      (es := fun z => z.1.1.2) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
      ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd)
  have row := PolyRaw.listFlatMap (h := fun z : Data × Entry => L z.1)
    (f := fun z b => emit z.1.2 z.2 b) (PolyRaw.fst.comp hl) inner
  have rows := hl.listFlatMap (f := fun p a => (L p).flatMap (emit p.2 a)) row
  exact (hl.comp PolyRaw.length).pair rows

private abbrev Input := Bits × Bits × Bits × List (Bits × Bits)
private def ones (m : ℕ) : Bits := List.replicate m true
private def unaryEdge (p : ℕ × ℕ) := (ones p.1, ones p.2)
private def binaryEdge (p : Bits × Bits) := (p.1.length, p.2.length)
private def inputGraph (p : Input) :=
  (p.2.2.1, (p.2.1.length, p.1.length) :: p.2.2.2.map binaryEdge)

private theorem poly_inputGraph : PolyRaw inputGraph := by
  have hr : PolyRaw (fun p : Input => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  refine (hr.comp PolyRaw.fst).pair (PolyRaw.cons
    (((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length).pair (PolyRaw.fst.comp PolyRaw.length))
    ((hr.comp PolyRaw.snd).listMap (f := fun _ p => binaryEdge p) ?_))
  exact ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length).pair
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.length)

private def scanStep (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if b then (q, if q = 3 then List.replicate 11 true ++ [false]
    else List.replicate 5 true ++ [false])
  else if q = 3 then (4, [true, false]) else if q = 4 then (3, [false])
  else (q + 1, [false])

private def readInput (q : Fin 5) := scan scanStep (fun _ => []) q

private theorem read_field (q : Fin 5) (hq : q ≠ 3) (m : ℕ) (r : Bits) :
    readInput q (ones m ++ false :: r) = delimit (bitEncode (ones m)) ++
      readInput (if q = 4 then 3 else q + 1) r := by
  induction m with
  | zero =>
    fin_cases q <;> first | rfl | contradiction
  | succ m ih =>
    rw [show ones (m + 1) = true :: ones m from List.replicate_succ ..]
    have step : scanStep q true = (q, [true, true, true, true, true, false]) := by
      simp [scanStep, hq]
    unfold readInput at *
    simp only [List.cons_append, scan, step, ih]
    rfl

private theorem read_pair (i j : ℕ) (r : Bits) :
    readInput 3 (ones i ++ false :: (ones j ++ false :: r)) =
      delimit (bitEncode (unaryEdge (i, j))) ++ readInput 3 r := by
  induction i with
  | zero =>
    change true :: false :: readInput 4 (ones j ++ false :: r) = _
    rw [read_field 4 (by decide)]
    rfl
  | succ i ih =>
    rw [show ones (i + 1) = true :: ones i from List.replicate_succ ..]
    change (List.replicate 11 true ++ [false]) ++
      readInput 3 (ones i ++ false :: (ones j ++ false :: r)) = _
    rw [ih]
    simp only [unaryEdge, ones, List.replicate_succ, PolyRaw.encode_pair, PolyRaw.encode_cons,
      PolyRaw.encode_bool, delimit, List.cons_append, List.nil_append]
    rfl

private theorem read_path (s t n : ℕ) (es : Edges) : readInput 0 (Path.encodeP s t n es) =
    bitEncode (ones s, ones t, ones n, es.map unaryEdge) := by
  let raw (e : ℕ × ℕ) := ones e.1 ++ false :: (ones e.2 ++ [false])
  have h : readInput 3 (es.flatMap raw) = bitEncode (es.map unaryEdge) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons]
      unfold raw
      rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append,
        read_pair, ih]
      rfl
  change readInput 0
    (ones s ++ false :: (ones t ++ false :: (ones n ++ false :: es.flatMap raw))) = _
  rw [read_field 0 (by decide), show (if (0 : Fin 5) = 4 then 3 else 0 + 1 : Fin 5) = 1 by decide,
    read_field 1 (by decide), show (if (1 : Fin 5) = 4 then 3 else 1 + 1 : Fin 5) = 2 by decide,
    read_field 2 (by decide), show (if (2 : Fin 5) = 4 then 3 else 2 + 1 : Fin 5) = 3 by decide, h]
  rfl

private theorem poly_output : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ s t n es,
    f (Path.encodeP s t n es) = bitEncode (output n ((t, s) :: es)) := by
  obtain ⟨f, hf, h⟩ := poly_inputGraph.comp poly_graph
  have hscan : IsPolyTime (readInput 0) := polyScan _ _ _
  refine ⟨f ∘ readInput 0, hscan.comp hf, fun s t n es => ?_⟩
  rw [Function.comp_apply, read_path, h]
  have hinv : binaryEdge ∘ unaryEdge = id := by ext <;> simp [binaryEdge, unaryEdge, ones]
  simp [inputGraph, List.map_map, hinv, ones]

private theorem translate_correct {s t : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (he : ∀ v, (t, v) ∉ es) :
    hamPathDec (Path.encodeP s t n es) =
      hamiltonianCircuitDirectedPathGraphsDec (bitEncode (output n ((t, s) :: es))) := by
  obtain ⟨hw, hm⟩ := output_spec (n := n) (by omega) ((t, s) :: es)
  have hw' : WellFormed (output n ((t, s) :: es)) := ⟨hw, tree_model hm⟩
  rw [Bool.eq_iff_iff, hamPathDec_encodeP]
  simp only [hamiltonianCircuitDirectedPathGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw', true_and]
  exact ⟨fun ⟨_, hp⟩ => expand hm hp, contract hs ht he hm⟩

private theorem sink (φ : Cslib.CookLevin.CNF) (v : ℕ) :
    (hpT φ.length (hamVars φ).length, v) ∉ hamEdges φ := by
  intro he
  obtain ⟨i, hi, h⟩ := hamEdges_cases he
  have hb := hpT_add_le (m := φ.length) hi
  have hl := le_hpT φ.length i
  simp only [hpR, hpT_succ] at h
  rcases h with h | h | ⟨l, hl, h⟩ | ⟨j, hj, h⟩ <;> omega

/-- **SAT reduces to HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Narasimhan (1989). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitDirectedPathGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitDirectedPathGraphsDec := by
  obtain ⟨f, hf, hrun⟩ := poly_output
  refine ⟨f ∘ reduceHam, isPolyTime_reduceHam.comp hf, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, reduceHam]
  split
  · rename_i φ _
    rw [toHam, hrun]
    exact translate_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (sink φ)
  · rw [noHam, hrun]
    exact translate_correct (by decide) (by decide) (by simp)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs
