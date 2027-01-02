/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.PinSound
import CSLibExt.Complexity.KeyTheorems.Fagin.Arith
import Mathlib.Tactic.Ring

/-!
# The pinned graph

Each vertex on an edge of a graph gets a pin: the walls of a grid mesh, two hosts and two partners.
The hosts of the pins of each edge are joined pairwise.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith (mul_add_uniq)

/- The local vertices of a pin. -/
inductive LV where
  | wall (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool))
  | host (s : Bool)
  | part (s : Bool)
deriving DecidableEq

/- The list of the values `f i j` for `i < a` and `j < b`. -/
def grid2 {α : Type} (a b : ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range a).flatMap fun i => (List.range b).map (f i)

private theorem mem_grid2 {α : Type} {a b : ℕ} {f : ℕ → ℕ → α} {x : α} :
    x ∈ grid2 a b f ↔ ∃ i < a, ∃ j < b, f i j = x := by
  simp [grid2]

private theorem nodup_grid2 {α : Type} {a b : ℕ} {f : ℕ → ℕ → α}
    (hf : ∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') : (grid2 a b f).Nodup := by
  unfold grid2
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun j j' h => (hf i j i j' h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hii' => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro x ⟨j, -, rfl⟩ ⟨j', -, h⟩
  exact hii' (hf i' j' i j h).1.symm

open MeshDrawing in
/- The local vertices of a pin for `k`, listed. -/
def lvList (k : ℕ) : List LV :=
  grid2 (k + 6) (2 * k + 11) (fun i j => .wall (.vert (i, j))) ++
  grid2 (k + 5) (2 * k + 11) (fun i j => .wall (.edge ((i, j), false))) ++
  grid2 (k + 6) (2 * k + 10) (fun i j => .wall (.edge ((i, j), true))) ++
  grid2 (k + 5) (2 * k + 11) (fun i j => .wall (.conn (i, j) ((i, j), false))) ++
  grid2 (k + 5) (2 * k + 11) (fun i j => .wall (.conn (i + 1, j) ((i, j), false))) ++
  grid2 (k + 6) (2 * k + 10) (fun i j => .wall (.conn (i, j) ((i, j), true))) ++
  grid2 (k + 6) (2 * k + 10) (fun i j => .wall (.conn (i, j + 1) ((i, j), true))) ++
  [.host false, .part false, .host true, .part true]

/- The local vertices that exist. -/
def LValid (k : ℕ) : LV → Prop
  | .wall w => gOk (k + 5) (2 * k + 10) w
  | _ => True

private theorem mem_lvList (k : ℕ) (v : LV) : v ∈ lvList k ↔ LValid k v := by
  cases v with
  | wall w =>
    cases w with
    | vert z =>
      obtain ⟨i, j⟩ := z
      simp [lvList, mem_grid2, LValid, gOk]; omega
    | edge e =>
      obtain ⟨⟨i, j⟩, d⟩ := e
      cases d <;> simp [lvList, mem_grid2, LValid, gOk] <;> omega
    | conn z e =>
      obtain ⟨⟨i, j⟩, d⟩ := e
      obtain ⟨a, b⟩ := z
      cases d <;> simp [lvList, mem_grid2, LValid, gOk, gEnds] <;> omega
  | host s => cases s <;> simp [lvList, LValid]
  | part s => cases s <;> simp [lvList, LValid]

/- Which block of `lvList` a local vertex belongs to. -/
private def blockOf : LV → ℕ
  | .wall (.vert _) => 1
  | .wall (.edge (_, false)) => 2
  | .wall (.edge (_, true)) => 3
  | .wall (.conn z (p, false)) => if z = p then 4 else 5
  | .wall (.conn z (p, true)) => if z = p then 6 else 7
  | _ => 8

private theorem blockOf_grid2 {a b n : ℕ} {f : ℕ → ℕ → LV} (hf : ∀ i j, blockOf (f i j) = n) :
    ∀ x ∈ grid2 a b f, blockOf x = n := by
  intro x hx
  obtain ⟨i, -, j, -, rfl⟩ := mem_grid2.mp hx
  exact hf i j

private theorem nodup_lvList (k : ℕ) : (lvList k).Nodup := by
  have blk : ∀ (l1 l2 : List LV) (n : ℕ), (∀ x ∈ l1, blockOf x < n) →
      (∀ x ∈ l2, blockOf x = n) → l1.Disjoint l2 := by
    intro l1 l2 n h1 h2 x hx1 hx2
    have := h1 x hx1; rw [h2 x hx2] at this; omega
  have b1 := blockOf_grid2 (a := k + 6) (b := 2 * k + 11) (n := 1)
    (f := fun i j => .wall (.vert (i, j))) (fun i j => rfl)
  have b2 := blockOf_grid2 (a := k + 5) (b := 2 * k + 11) (n := 2)
    (f := fun i j => .wall (.edge ((i, j), false))) (fun i j => rfl)
  have b3 := blockOf_grid2 (a := k + 6) (b := 2 * k + 10) (n := 3)
    (f := fun i j => .wall (.edge ((i, j), true))) (fun i j => rfl)
  have b4 := blockOf_grid2 (a := k + 5) (b := 2 * k + 11) (n := 4)
    (f := fun i j => .wall (.conn (i, j) ((i, j), false))) (fun i j => by simp [blockOf])
  have b5 := blockOf_grid2 (a := k + 5) (b := 2 * k + 11) (n := 5)
    (f := fun i j => .wall (.conn (i + 1, j) ((i, j), false))) (fun i j => by simp [blockOf])
  have b6 := blockOf_grid2 (a := k + 6) (b := 2 * k + 10) (n := 6)
    (f := fun i j => .wall (.conn (i, j) ((i, j), true))) (fun i j => by simp [blockOf])
  have b7 := blockOf_grid2 (a := k + 6) (b := 2 * k + 10) (n := 7)
    (f := fun i j => .wall (.conn (i, j + 1) ((i, j), true))) (fun i j => by simp [blockOf])
  have b8 : ∀ x ∈ ([.host false, .part false, .host true, .part true] : List LV),
    blockOf x = 8 := by
    simp [blockOf]
  have inj : ∀ (a b : ℕ) (f : ℕ → ℕ → LV), (∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') →
      (grid2 a b f).Nodup := fun a b f hf => nodup_grid2 hf
  unfold lvList
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append
    (List.Nodup.append (List.Nodup.append (List.Nodup.append ?n1 ?n2 ?d2) ?n3 ?d3) ?n4 ?d4) ?n5 ?d5)
    ?n6 ?d6) ?n7 ?d7) (by decide) ?d8
  case n1 | n2 | n3 | n4 | n5 | n6 | n7 =>
    exact inj _ _ _ (fun i j i' j' h => by
      simp only [LV.wall.injEq, MWall.vert.injEq, MWall.edge.injEq, MWall.conn.injEq,
        Prod.mk.injEq, and_true] at h; omega)
  case d2 => exact blk _ _ 2 (fun x hx => by rw [b1 x hx]; omega) b2
  case d3 => exact blk _ _ 3 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with hx | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega) b3
  case d4 => exact blk _ _ 4 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with (hx | hx) | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega
    · rw [b3 x hx]; omega) b4
  case d5 => exact blk _ _ 5 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with ((hx | hx) | hx) | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega
    · rw [b3 x hx]; omega
    · rw [b4 x hx]; omega) b5
  case d6 => exact blk _ _ 6 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega
    · rw [b3 x hx]; omega
    · rw [b4 x hx]; omega
    · rw [b5 x hx]; omega) b6
  case d7 => exact blk _ _ 7 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega
    · rw [b3 x hx]; omega
    · rw [b4 x hx]; omega
    · rw [b5 x hx]; omega
    · rw [b6 x hx]; omega) b7
  case d8 => exact blk _ _ 8 (fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
    · rw [b1 x hx]; omega
    · rw [b2 x hx]; omega
    · rw [b3 x hx]; omega
    · rw [b4 x hx]; omega
    · rw [b5 x hx]; omega
    · rw [b6 x hx]; omega
    · rw [b7 x hx]; omega) b8

open MeshDrawing

/- Adjacency inside a pin. -/
def LAdj (k : ℕ) : LV → LV → Prop
  | .wall w, .wall w' => w.Adj w'
  | .host s, .wall (.edge e) => ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 5 ∧ e = door k (oyOf k s) true r
  | .wall (.edge e), .host s => ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 5 ∧ e = door k (oyOf k s) true r
  | .part s, .wall (.edge e) => ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 4 ∧ e = door k (oyOf k s) false r
  | .wall (.edge e), .part s => ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 4 ∧ e = door k (oyOf k s) false r
  | .host s, .part s' => s = s'
  | .part s, .host s' => s = s'
  | _, _ => False

theorem lAdj_symm (k : ℕ) {v v' : LV} (h : LAdj k v v') : LAdj k v' v := by
  cases v with
  | wall w =>
    cases v' with
    | wall w' =>
      cases w <;> cases w' <;> simp_all [LAdj, MWall.Adj]
    | host s => cases w <;> simp_all [LAdj]
    | part s => cases w <;> simp_all [LAdj]
  | host s => cases v' with
    | wall w' => cases w' <;> simp_all [LAdj]
    | host s' => simp [LAdj] at h
    | part s' => simp_all [LAdj]
  | part s => cases v' with
    | wall w' => cases w' <;> simp_all [LAdj]
    | host s' => simp_all [LAdj]
    | part s' => simp [LAdj] at h

private theorem lAdj_irrefl (k : ℕ) (v : LV) : ¬ LAdj k v v := by
  cases v with
  | wall w => cases w <;> simp [LAdj, MWall.Adj]
  | host s => simp [LAdj]
  | part s => simp [LAdj]

/- The number of local vertices of a pin. -/
def pinSize (k : ℕ) : ℕ := (lvList k).length

/- The local vertex at a position. -/
def lv (k a : ℕ) : LV := (lvList k).getD a (.host false)

/- The position of a local vertex. -/
def lidx (k : ℕ) (v : LV) : ℕ := (lvList k).idxOf v

theorem lidx_lt {k : ℕ} {v : LV} (hv : LValid k v) : lidx k v < pinSize k :=
  List.idxOf_lt_length_of_mem ((mem_lvList k v).mpr hv)

private theorem lv_lidx {k : ℕ} {v : LV} (hv : LValid k v) : lv k (lidx k v) = v := by
  unfold lv lidx
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem ((mem_lvList k v).mpr hv)),
    List.getElem_idxOf]

theorem lidx_lv {k a : ℕ} (ha : a < pinSize k) : lidx k (lv k a) = a := by
  unfold lv lidx
  rw [List.getD_eq_getElem _ _ ha]
  exact (nodup_lvList k).idxOf_getElem a ha

theorem lv_valid {k a : ℕ} (ha : a < pinSize k) : LValid k (lv k a) := by
  rw [← mem_lvList]; unfold lv; rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha

open Classical in
/- The edges inside a pin, each once, from the smaller position to the larger. -/
noncomputable def localEdges (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (pinSize k)).flatMap fun a => (List.range (pinSize k)).filterMap fun b =>
    if a < b ∧ LAdj k (lv k a) (lv k b) then some (a, b) else none

theorem mem_localEdges {k a b : ℕ} :
    (a, b) ∈ localEdges k ↔ a < b ∧ b < pinSize k ∧ LAdj k (lv k a) (lv k b) := by
  classical
  simp only [localEdges, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc.1, hb', hc.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, by omega, b, h2, by rw [ite_eq_left ⟨h1, h3⟩]⟩

theorem nodup_localEdges (k : ℕ) : (localEdges k).Nodup := by
  classical
  unfold localEdges
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ List.nodup_range
    intro b b' x hx hx'
    split_ifs at hx hx' with h1 h2
    · simp only [Option.mem_def, Option.some.injEq] at hx hx'
      rw [← hx'] at hx
      simp only [Prod.mk.injEq] at hx
      exact hx.2
    all_goals simp at hx hx'
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ a' _ haa' => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_filterMap, List.mem_range]
    rintro x ⟨b, -, hb⟩ ⟨b', -, hb'⟩
    split_ifs at hb hb' with h1 h2
    · simp only [Option.some.injEq] at hb hb'
      rw [← hb'] at hb
      simp only [Prod.mk.injEq] at hb
      exact haa' hb.1

/- The position of a host in its pin. -/
def hostIdx (k : ℕ) (s : Bool) : ℕ := lidx k (.host s)

/- The four edges between the hosts of the pins of an edge. -/
def crossEdges (k : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(e.1 * pinSize k + hostIdx k false, e.2 * pinSize k + hostIdx k false),
   (e.1 * pinSize k + hostIdx k false, e.2 * pinSize k + hostIdx k true),
   (e.1 * pinSize k + hostIdx k true, e.2 * pinSize k + hostIdx k false),
   (e.1 * pinSize k + hostIdx k true, e.2 * pinSize k + hostIdx k true)]

/- The vertices that lie on an edge, each once. -/
def pinVerts (I : BkVPGInstance) : List ℕ := (I.2.flatMap fun e => [e.1, e.2]).dedup

theorem mem_pinVerts {I : BkVPGInstance} {x : ℕ} : x ∈ pinVerts I ↔
    ∃ e ∈ I.2, e.1 = x ∨ e.2 = x := by
  simp only [pinVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩⟩

/- **The pinned graph**: a pin for each vertex on an edge, the hosts of the pins of each edge
joined; the local vertices of the other vertices stay isolated. -/
noncomputable def pins (k : ℕ) (I : BkVPGInstance) : BkVPGInstance :=
  (I.1 * pinSize k, (pinVerts I).flatMap (fun x => (localEdges k).map fun e =>
    (x * pinSize k + e.1, x * pinSize k + e.2)) ++ I.2.flatMap (crossEdges k))

theorem pinSize_pos (k : ℕ) : 0 < pinSize k :=
  List.length_pos_of_mem ((mem_lvList k (.host false)).mpr trivial)

theorem hostIdx_lt (k : ℕ) (s : Bool) : hostIdx k s < pinSize k := lidx_lt trivial

theorem mem_pins {k : ℕ} {I : BkVPGInstance} {g g' : ℕ} :
    (g, g') ∈ (pins k I).2 ↔
      (∃ x ∈ pinVerts I, ∃ a b, (a, b) ∈ localEdges k ∧ g = x * pinSize k + a ∧
        g' = x * pinSize k + b) ∨
      (∃ e ∈ I.2, ∃ s s', g = e.1 * pinSize k + hostIdx k s ∧
        g' = e.2 * pinSize k + hostIdx k s') := by
  simp only [pins, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, ⟨a, b⟩, hab, h1, h2⟩ | ⟨e, he, h⟩)
    · exact .inl ⟨x, hx, a, b, hab, h1.symm, h2.symm⟩
    · right
      simp only [crossEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, he, false, false, h1, h2⟩
      · exact ⟨e, he, false, true, h1, h2⟩
      · exact ⟨e, he, true, false, h1, h2⟩
      · exact ⟨e, he, true, true, h1, h2⟩
  · rintro (⟨x, hx, a, b, hab, rfl, rfl⟩ | ⟨e, he, s, s', rfl, rfl⟩)
    · exact .inl ⟨x, hx, (a, b), hab, rfl, rfl⟩
    · right
      refine ⟨e, he, ?_⟩
      cases s <;> cases s' <;> simp [crossEdges]

/- The vertex of the pinned graph for the local vertex `v` of the pin of `x`. -/
def vtx (k x : ℕ) (v : LV) : ℕ := x * pinSize k + lidx k v

theorem vtx_lt {k : ℕ} {I : BkVPGInstance} {x : ℕ} {v : LV} (hx : x < I.1) (hv : LValid k v) :
    vtx k x v < (pins k I).1 := by
  have := lidx_lt hv
  simp only [pins, vtx]
  calc x * pinSize k + lidx k v < x * pinSize k + pinSize k := by omega
    _ = (x + 1) * pinSize k := by ring
    _ ≤ I.1 * pinSize k := Nat.mul_le_mul_right _ hx

theorem graph_adj {n : ℕ} {E : List (ℕ × ℕ)} {g g' : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj g g' ↔
      g ≠ g' ∧ ((g.1, g'.1) ∈ E ∨ (g'.1, g.1) ∈ E) := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq]

theorem lidx_inj {k : ℕ} {v v' : LV} (hv : LValid k v) (hv' : LValid k v')
    (h : lidx k v = lidx k v') : v = v' := by
  rw [← lv_lidx hv, ← lv_lidx hv', h]

/- **Adjacency inside the pin** of a vertex on an edge, in a well-formed instance. -/
theorem adj_same {k : ℕ} {I : BkVPGInstance} (hI : WellFormed I) {x : ℕ} (hx : x < I.1)
    (hxV : x ∈ pinVerts I) {v v' : LV} (hv : LValid k v) (hv' : LValid k v') :
    (Graph (pins k I)).Adj ⟨vtx k x v, vtx_lt hx hv⟩ ⟨vtx k x v', vtx_lt hx hv'⟩ ↔ LAdj k v v' := by
  have hP := pinSize_pos k
  rw [Graph, graph_adj]
  simp only [ne_eq, Fin.mk.injEq]
  constructor
  · rintro ⟨-, h | h⟩ <;> rcases mem_pins.mp h with ⟨x', -, a, b, hab, h1, h2⟩ |
      ⟨e, he, s, s', h1, h2⟩
    · obtain ⟨-, rfl⟩ := mul_add_uniq (lidx_lt hv) (by have := mem_localEdges.mp hab; omega) h1
      obtain ⟨-, rfl⟩ := mul_add_uniq (lidx_lt hv') (mem_localEdges.mp hab).2.1 h2
      have := (mem_localEdges.mp hab).2.2
      rwa [lv_lidx hv, lv_lidx hv'] at this
    · obtain ⟨rfl, -⟩ := mul_add_uniq (lidx_lt hv) (hostIdx_lt k s) h1
      obtain ⟨h3, -⟩ := mul_add_uniq (lidx_lt hv') (hostIdx_lt k s') h2
      exact absurd h3 (hI.2 e he).2.2.1
    · obtain ⟨-, rfl⟩ := mul_add_uniq (lidx_lt hv') (by have := mem_localEdges.mp hab; omega) h1
      obtain ⟨-, rfl⟩ := mul_add_uniq (lidx_lt hv) (mem_localEdges.mp hab).2.1 h2
      have := (mem_localEdges.mp hab).2.2
      rw [lv_lidx hv, lv_lidx hv'] at this
      exact lAdj_symm k this
    · obtain ⟨rfl, -⟩ := mul_add_uniq (lidx_lt hv') (hostIdx_lt k s) h1
      obtain ⟨h3, -⟩ := mul_add_uniq (lidx_lt hv) (hostIdx_lt k s') h2
      exact absurd h3 (hI.2 e he).2.2.1
  · intro h
    have hne : v ≠ v' := fun e => lAdj_irrefl k v (e ▸ h)
    refine ⟨fun e => hne (lidx_inj hv hv' (by simp only [vtx] at e; omega)), ?_⟩
    rcases Nat.lt_or_ge (lidx k v) (lidx k v') with hl | hl
    · left
      exact mem_pins.mpr (.inl ⟨x, hxV, _, _, mem_localEdges.mpr ⟨hl, lidx_lt hv',
        by rw [lv_lidx hv, lv_lidx hv']; exact h⟩, rfl, rfl⟩)
    · right
      have hl' : lidx k v' < lidx k v := by
        rcases Nat.eq_or_lt_of_le hl with e | e
        · exact absurd (lidx_inj hv hv' e.symm) hne
        · exact e
      exact mem_pins.mpr (.inl ⟨x, hxV, _, _, mem_localEdges.mpr ⟨hl', lidx_lt hv,
        by rw [lv_lidx hv, lv_lidx hv']; exact lAdj_symm k h⟩, rfl, rfl⟩)

/- **Adjacency between pins.** -/
theorem adj_cross {k : ℕ} {I : BkVPGInstance} {x y : ℕ} (hx : x < I.1) (hy : y < I.1) (hxy : x ≠ y)
    {v v' : LV} (hv : LValid k v) (hv' : LValid k v') :
    (Graph (pins k I)).Adj ⟨vtx k x v, vtx_lt hx hv⟩ ⟨vtx k y v', vtx_lt hy hv'⟩ ↔
      (∃ s, v = .host s) ∧ (∃ s', v' = .host s') ∧ ((x, y) ∈ I.2 ∨ (y, x) ∈ I.2) := by
  have hP := pinSize_pos k
  rw [Graph, graph_adj]
  simp only [ne_eq, Fin.mk.injEq]
  constructor
  · rintro ⟨-, h | h⟩ <;> rcases mem_pins.mp h with ⟨x', -, a, b, hab, h1, h2⟩ |
      ⟨e, he, s, s', h1, h2⟩
    · obtain ⟨rfl, -⟩ := mul_add_uniq (lidx_lt hv) (by have := mem_localEdges.mp hab; omega) h1
      obtain ⟨h3, -⟩ := mul_add_uniq (lidx_lt hv') (mem_localEdges.mp hab).2.1 h2
      exact (hxy (by omega)).elim
    · obtain ⟨h3, h4⟩ := mul_add_uniq (lidx_lt hv) (hostIdx_lt k s) h1
      obtain ⟨h5, h6⟩ := mul_add_uniq (lidx_lt hv') (hostIdx_lt k s') h2
      refine ⟨⟨s, lidx_inj hv trivial h4⟩, ⟨s', lidx_inj hv' trivial h6⟩, .inl ?_⟩
      rw [h3, h5]; exact he
    · obtain ⟨rfl, -⟩ := mul_add_uniq (lidx_lt hv') (by have := mem_localEdges.mp hab; omega) h1
      obtain ⟨h3, -⟩ := mul_add_uniq (lidx_lt hv) (mem_localEdges.mp hab).2.1 h2
      exact (hxy (by omega)).elim
    · obtain ⟨h3, h4⟩ := mul_add_uniq (lidx_lt hv') (hostIdx_lt k s) h1
      obtain ⟨h5, h6⟩ := mul_add_uniq (lidx_lt hv) (hostIdx_lt k s') h2
      refine ⟨⟨s', lidx_inj hv trivial h6⟩, ⟨s, lidx_inj hv' trivial h4⟩, .inr ?_⟩
      rw [h3, h5]; exact he
  · rintro ⟨⟨s, rfl⟩, ⟨s', rfl⟩, h | h⟩
    · refine ⟨fun e => hxy (mul_add_uniq (lidx_lt hv) (lidx_lt hv') e).1,
        .inl (mem_pins.mpr (.inr ?_))⟩
      exact ⟨(x, y), h, s, s', rfl, rfl⟩
    · refine ⟨fun e => hxy (mul_add_uniq (lidx_lt hv) (lidx_lt hv') e).1,
        .inr (mem_pins.mpr (.inr ?_))⟩
      exact ⟨(y, x), h, s', s, rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
