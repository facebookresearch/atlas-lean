/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SAT reduces to MONOPOLAR GRAPH RECOGNITION

`Cslib.Complexity.Karp.reduceCol` reduces SAT to 3-colorability, and
`GraphColoring.Transducer.convF` replaces every edge of its graph by a gadget, so that no edge is
listed twice, and writes the new edge list in binary. This module maps the graph so obtained, the
source graph, to a graph made of blocks of fourteen vertices, where block `k` serves the source
vertex `k` and the source edge of index `k`, if they exist. Fix a partition of the new graph into a
stable set `A` and a rest that induces disjoint cliques. Then every induced path on three vertices
meets `A`.

* Places 0 and 1 of a block are two adjacent roots, both joined to the three color vertices at
  places 2, 3 and 4. A root is not in `A`: otherwise the other root and two color vertices would be
  an induced path outside `A`.
* Places 5, 6 and 7 are a path of testers, each joined to the color vertex of its color. One of them
  is in `A`, so its color vertex is not. The source vertex gets this color.
* Places 8 to 13 are two adjacent copies of each color, one for each end of the source edge, joined
  to the color vertex of that color in the block of this end. If an end gets color `i`, then its
  copy of color `i` is in `A`: otherwise this copy, the color vertex and a root would be an induced
  path outside `A`. As the two copies of color `i` are adjacent, the ends get different colors.

Conversely, given a 3-coloring, `A` takes from each block the two color vertices of the colors that
its source vertex does not have, the tester of the color it has, and the copies of the colors of the
ends of its source edge. Block `k` serves source vertex `k` and source edge `k` whenever they exist.
A block without a source vertex takes an arbitrary colour; a block without a source edge has no
wires to endpoints and puts no copies in `A`. What remains of a block consists of the triangle of
the roots and a color vertex, and of edges and single vertices among the testers and among the
copies.

The formal proof is written here. For the underlying NP-hardness result: Farrugia (2004), Theorem 2;
ISGCI, class `gc_1272`.

Sources:
- A. Farrugia, "Vertex-partitioning into fixed additive induced-hereditary properties is
  NP-hard", Electronic Journal of Combinatorics 11 (2004), #R46, doi:10.37236/1799
  (arXiv:math/0306158; Theorem 2);
- ISGCI (https://www.graphclasses.org/classes/gc_1272.html), class monopolar, problem
  "Recognition": NP-complete, citing Farrugia.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

open Cslib.Complexity.Karp
open ThreeColorabilityMonopolar (IsMonopolar)

private abbrev Edges := List (ℕ × ℕ)

/-! ### The graph -/

-- The places joined inside every block.
private def block : Edges :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7),
    (8, 11), (9, 12), (10, 13)]

-- The color vertices of the first end of a source edge are joined to the first copies.
private def left : Edges := [(2, 8), (3, 9), (4, 10)]

-- Those of the second end are joined to the second copies.
private def right : Edges := [(2, 11), (3, 12), (4, 13)]

-- All pairs of places that an edge can join.
private def places : Edges := block ++ (left ++ right)

-- Join places of block `q` to places of block `k`.
private def wires (q k : ℕ) (l : Edges) : Edges :=
  l.map fun s => (14 * q + s.1, 14 * k + s.2)

-- The edges that end in block `k`: its own, and those from the ends of the `k`-th source edge.
private def cell (es : Edges) (k : ℕ) : Edges :=
  wires k k block ++ es[k]?.toList.flatMap fun e => wires e.1 k left ++ wires e.2 k right

-- The edges of the new graph, on `B` blocks.
private def edges (B : ℕ) (es : Edges) : Edges := (List.range B).flatMap (cell es)

-- The places of the two ends of an edge.
private def place (x : ℕ × ℕ) : ℕ × ℕ := (x.1 % 14, x.2 % 14)

private theorem places_lt : ∀ s ∈ places, s.1 < s.2 ∧ s.2 < 14 := by decide

private theorem block_subset : block ⊆ places := by decide

private theorem left_subset : left ⊆ places := by decide

private theorem right_subset : right ⊆ places := by decide

private theorem place_wire {q k : ℕ} {s : ℕ × ℕ} (hs : s ∈ places) :
    place (14 * q + s.1, 14 * k + s.2) = s := by
  have := places_lt s hs
  ext <;> simp only [place] <;> omega

private theorem mem_wires {q k : ℕ} {l : Edges} (hl : l ⊆ places) {x : ℕ × ℕ} :
    x ∈ wires q k l ↔ x.1 / 14 = q ∧ x.2 / 14 = k ∧ place x ∈ l := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    have := places_lt s (hl hs)
    exact ⟨by dsimp; omega, by dsimp; omega, by rwa [place_wire (hl hs)]⟩
  · rintro ⟨rfl, rfl, h⟩
    exact List.mem_map.mpr ⟨_, h, Prod.ext (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)⟩

private theorem mem_cell {es : Edges} {k : ℕ} {x : ℕ × ℕ} :
    x ∈ cell es k ↔ x.2 / 14 = k ∧ (x.1 / 14 = k ∧ place x ∈ block ∨ ∃ e, es[k]? = some e ∧
      (x.1 / 14 = e.1 ∧ place x ∈ left ∨ x.1 / 14 = e.2 ∧ place x ∈ right)) := by
  simp only [cell, List.mem_append, List.mem_flatMap, Option.mem_toList, mem_wires block_subset,
    mem_wires left_subset, mem_wires right_subset]
  grind

private theorem mem_edges {B : ℕ} {es : Edges} {x : ℕ × ℕ} :
    x ∈ edges B es ↔ x.2 / 14 < B ∧ x ∈ cell es (x.2 / 14) := by
  simp only [edges, List.mem_flatMap, List.mem_range, mem_cell]
  grind

private theorem place_mem {B : ℕ} {es : Edges} {x : ℕ × ℕ} (h : x ∈ edges B es) :
    place x ∈ places := by
  simp only [places, List.mem_append]
  grind [mem_cell.mp (mem_edges.mp h).2]

private theorem wellFormed_edges {B : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < B ∧ e.2 < B) :
    WellFormed (14 * B, edges B es) := by
  constructor
  · have h {q k : ℕ} {l : Edges} (hl : l ⊆ places) : (wires q k l).map place = l := by
      rw [wires, List.map_map]
      exact (List.map_congr_left fun s hs => place_wire (hl hs)).trans l.map_id
    refine List.nodup_flatMap.mpr ⟨fun k _ => .of_map place ?_, ?_⟩
    · cases h' : es[k]? <;>
        simp only [cell, h', Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, h block_subset, h left_subset, h right_subset] <;> decide
    · exact List.nodup_range.imp fun hne => show List.Disjoint _ _ from
        fun x hx hy => hne ((mem_cell.mp hx).1.symm.trans (mem_cell.mp hy).1)
  · intro x hx
    have ht := places_lt _ (place_mem hx)
    dsimp only [place] at ht
    obtain ⟨hB, hx⟩ := mem_edges.mp hx
    have : x.1 / 14 < B := by
      rcases (mem_cell.mp hx).2 with ⟨h, -⟩ | ⟨e, he, h⟩
      · omega
      · have := hb e (List.mem_of_getElem? he)
        omega
    exact ⟨by dsimp; omega, by dsimp; omega, fun e => ht.1.ne (by rw [e]),
      fun hx' => ht.1.not_gt (places_lt _ (place_mem hx')).1⟩

private theorem adj_of_mem {B : ℕ} {es : Edges} {u v : Fin (14 * B)}
    (h : (u.val, v.val) ∈ cell es (v / 14)) : (edgeGraph (14 * B) (edges B es)).Adj u v := by
  have h := mem_edges.mpr ⟨Nat.div_lt_of_lt_mul v.isLt, h⟩
  exact ⟨fun e => (places_lt _ (place_mem h)).1.ne (by rw [e]; rfl), .inl h⟩

private theorem adj_of_block {B : ℕ} {es : Edges} {u v : Fin (14 * B)}
    (hq : u.val / 14 = v / 14) (h : (u.val % 14, v.val % 14) ∈ block) :
    (edgeGraph (14 * B) (edges B es)).Adj u v :=
  adj_of_mem (mem_cell.mpr ⟨rfl, .inl ⟨hq, h⟩⟩)

/-! ### From a coloring to a partition -/

-- It suffices to mark a stable side and to label the other vertices by their cliques.
private theorem monopolar_of_label {n : ℕ} {G : SimpleGraph (Fin n)} {α : Type}
    (side : Fin n → Bool) (label : Fin n → α)
    (hs : ∀ u v, G.Adj u v → side u = side v → side u = false ∧ label u = label v)
    (hl : ∀ u v, label u = label v → u = v ∨ G.Adj u v) : IsMonopolar G := by
  let A : Set (Fin n) := {u | side u = true}
  have out (u : ↥Aᶜ) : side u = false := Bool.eq_false_iff.mpr u.2
  have clique {u v : ↥Aᶜ} (w : (G.induce Aᶜ).Walk u v) : label u = label v := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hs _ _ h ((out _).trans (out _).symm)).2.trans ih
  exact ⟨A, fun u hu v hv _ h => Bool.false_ne_true ((hs u v h (hu.trans hv.symm)).1.symm.trans hu),
    fun u v hne ⟨w⟩ => (hl u v (clique w)).resolve_left fun h => hne (Subtype.ext h)⟩

-- The stable places of a block whose vertex has color `c` and whose edge has ends of colors `l`
-- and `r` (`none` if there is no such edge).
private def side (c : Fin 3) (l r : Option (Fin 3)) (t : ℕ) : Bool :=
  [false, false, c != 0, c != 1, c != 2, c == 0, c == 1, c == 2,
    l == some 0, l == some 1, l == some 2, r == some 0, r == some 1, r == some 2].getD t false

-- A label for the clique of a place. Places with the same label are equal or joined.
private def label (c : Fin 3) (t : ℕ) : ℕ :=
  [0, 0, if c = 0 then 0 else 2, if c = 1 then 0 else 3, if c = 2 then 0 else 4,
    if c = 2 then 6 else 5, 6, if c = 0 then 6 else 7, 8, 9, 10, 8, 9, 10].getD t 0

private theorem side_block : ∀ c l r, (l = r → l = none) → ∀ s ∈ block,
    side c l r s.1 = side c l r s.2 → side c l r s.1 = false ∧ label c s.1 = label c s.2 := by
  decide

private theorem side_ends (c c' : Fin 3) (l r o : Option (Fin 3)) :
    (∀ s ∈ left, side c l r s.1 ≠ side c' (some c) o s.2) ∧
    ∀ s ∈ right, side c l r s.1 ≠ side c' o (some c) s.2 := by
  simp [left, right, side, bne]

private theorem label_block : ∀ c, ∀ t t' : Fin 14, label c t = label c t' →
    t = t' ∨ (t.val, t'.val) ∈ block ∨ (t'.val, t.val) ∈ block := by
  decide

private theorem monopolar_of_coloring {B : ℕ} {es : Edges} {f : ℕ → Fin 3} (hf : ColProper f es) :
    IsMonopolar (edgeGraph (14 * B) (edges B es)) := by
  let S (u : ℕ) := side (f (u / 14)) (es[u / 14]?.map (f ·.1)) (es[u / 14]?.map (f ·.2)) (u % 14)
  let L (u : ℕ) := (u / 14, label (f (u / 14)) (u % 14))
  have edge : ∀ x ∈ edges B es, S x.1 = S x.2 → S x.1 = false ∧ L x.1 = L x.2 := by
    intro x hx
    rcases (mem_cell.mp (mem_edges.mp hx).2).2 with ⟨hq, h⟩ | ⟨e, he, ⟨hq, h⟩ | ⟨hq, h⟩⟩
    · simp only [S, L, hq, Prod.mk.injEq, true_and]
      refine side_block _ _ _ ?_ _ h
      cases he : es[x.2 / 14]? with
      | none => simp
      | some e => simpa using hf e (List.mem_of_getElem? he)
    · simp only [S, he, hq]
      exact fun h' => ((side_ends _ _ _ _ _).1 _ h h').elim
    · simp only [S, he, hq]
      exact fun h' => ((side_ends _ _ _ _ _).2 _ h h').elim
  refine monopolar_of_label (S ·) (L ·) (fun u v h hS => ?_) fun u v h => ?_
  · rcases h.2 with h | h
    · exact edge _ h hS
    · have := edge _ h hS.symm
      exact ⟨hS.trans this.1, this.2.symm⟩
  · obtain ⟨hq, hl⟩ := Prod.mk.inj h
    rw [hq] at hl
    rcases label_block _ ⟨u % 14, Nat.mod_lt _ (by decide)⟩ ⟨v % 14, Nat.mod_lt _ (by decide)⟩ hl
      with h | h | h
    · have := Fin.mk.inj h
      exact .inl (Fin.ext (by omega))
    · exact .inr (adj_of_block hq h)
    · exact .inr (adj_of_block hq.symm h).symm

/-! ### From a partition to a coloring -/

-- Different places that no edge joins.
private abbrev Apart (t t' : ℕ) : Prop :=
  t % 14 ≠ t' % 14 ∧ (t % 14, t' % 14) ∉ places ∧ (t' % 14, t % 14) ∉ places

private theorem color_places : ∀ i : Fin 3,
    ((0 % 14, (2 + i.val) % 14) ∈ block ∧ ((8 + i.val) % 14, (11 + i.val) % 14) ∈ block) ∧
    ((2 + i.val) % 14, (8 + i.val) % 14) ∈ left ∧
    ((2 + i.val) % 14, (11 + i.val) % 14) ∈ right := by
  decide

private theorem copies_apart : ∀ i : Fin 3, Apart 0 (8 + i) ∧ Apart 0 (11 + i) := by decide

private theorem coloring_of_monopolar {B : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < B ∧ e.2 < B)
    (hl : es.length ≤ B) (h : IsMonopolar (edgeGraph (14 * B) (edges B es))) :
    ∃ f, ColProper f es := by
  obtain ⟨A, hA, hC⟩ := h
  let G := edgeGraph (14 * B) (edges B es)
  -- The vertex at place `t` of block `q`.
  let V (q : Fin B) (t : ℕ) : Fin (14 * B) :=
    ⟨14 * q + t % 14, by have := Nat.mod_lt t (show 14 > 0 by decide); omega⟩
  have hV (q : Fin B) (t : ℕ) : (V q t).val / 14 = q ∧ (V q t).val % 14 = t % 14 := by
    dsimp [V]
    omega
  have join (q : Fin B) {t t' : ℕ} (h : (t % 14, t' % 14) ∈ block) : G.Adj (V q t) (V q t') :=
    adj_of_block (by simp only [hV]) (by simpa only [hV] using h)
  have wire {q k : Fin B} {t t' : ℕ} {e : ℕ × ℕ} (he : es[k.val]? = some e)
      (h : q.val = e.1 ∧ (t % 14, t' % 14) ∈ left ∨ q.val = e.2 ∧ (t % 14, t' % 14) ∈ right) :
      G.Adj (V q t) (V k t') :=
    adj_of_mem (mem_cell.mpr ⟨rfl, .inr ⟨e, by simpa only [hV] using he,
      by simpa only [place, hV] using h⟩⟩)
  have avoid {u v : Fin (14 * B)} (hu : u ∈ A) (h : G.Adj u v) : v ∉ A :=
    fun hv => hA hu hv h.ne h
  -- An induced path on three vertices meets `A`.
  have forced {q q' q'' : Fin B} {t t' t'' : ℕ} (hu : V q t ∉ A) (hv : V q' t' ∉ A)
      (h : G.Adj (V q t) (V q' t')) (h' : G.Adj (V q' t') (V q'' t''))
      (ht : Apart t t'') : V q'' t'' ∈ A := by
    by_contra hw
    have hr := (show (G.induce Aᶜ).Adj ⟨_, hu⟩ ⟨_, hv⟩ from h).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨_, hv⟩ ⟨_, hw⟩ from h').reachable
    have hs : G.Adj (V q t) (V q'' t'') := hC _ _ (fun e => ht.1 (by
      rw [← (hV q t).2, ← (hV q'' t'').2, show V q t = V q'' t'' from congrArg Subtype.val e])) hr
    rcases hs.2 with h | h
    · exact ht.2.1 (by simpa only [place, hV] using place_mem h)
    · exact ht.2.2 (by simpa only [place, hV] using place_mem h)
  have root (q : Fin B) : V q 0 ∉ A := fun h => avoid h (join q (t' := 3) (by decide))
    (forced (t := 2) (t' := 1) (avoid h (join q (by decide))) (avoid h (join q (by decide)))
      (join q (by decide)).symm (join q (by decide)) (by decide))
  have color (q : Fin B) : ∃ i : Fin 3, V q (2 + i) ∉ A := by
    by_contra! H
    exact avoid (H 2) (join q (t' := 7) (by decide))
      (forced (t := 5) (t' := 6) (avoid (H 0) (join q (by decide)))
        (avoid (H 1) (join q (by decide))) (join q (by decide)) (join q (by decide)) (by decide))
  choose f hf using color
  refine ⟨fun v => if h : v < B then f ⟨v, h⟩ else 0, fun e he heq => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb e he
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
  let j : Fin B := ⟨k, hk.trans_le hl⟩
  have hj : es[j.val]? = some e := List.getElem?_eq_some_iff.mpr ⟨hk, hke⟩
  simp only [h₁, h₂, dite_true] at heq
  have hf₁ := hf ⟨e.1, h₁⟩
  have hf₂ := hf ⟨e.2, h₂⟩
  rw [← heq] at hf₂
  obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := color_places (f ⟨e.1, h₁⟩)
  obtain ⟨p₅, p₆⟩ := copies_apart (f ⟨e.1, h₁⟩)
  -- Both copies of the common color are in `A`, but they are adjacent.
  exact avoid (forced (root _) hf₁ (join _ p₁) (wire hj (.inl ⟨rfl, p₃⟩)) p₅) (join j p₂)
    (forced (root _) hf₂ (join _ p₁) (wire hj (.inr ⟨rfl, p₄⟩)) p₆)

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open GraphColoring.Hardness (target gad gad_good colorable_target_iff convF_encodeE reduceCol_range)

private theorem poly_wires {α : Type} [MetaMathlibExt.BitstringEncoding α] {q k : α → ℕ}
    (hq : PolyRaw q) (hk : PolyRaw k) (l : Edges) : PolyRaw fun a => wires (q a) (k a) l := by
  unfold wires
  exact PolyRaw.map_const l (f := fun s a => (14 * q a + s.1, 14 * k a + s.2))
    fun s _ => by fun_prop

private theorem poly_cell : PolyRaw fun p : Edges × ℕ => cell p.1 p.2 := by
  have look : PolyRaw fun p : Edges × ℕ => p.1[p.2]?.toList :=
    PolyRaw.dropTakeOne.congr fun p => by rw [List.take_one, List.head?_drop]
  have hk : PolyRaw fun p : (Edges × ℕ) × (ℕ × ℕ) => p.1.2 := PolyRaw.fst.comp .snd
  exact (poly_wires .snd .snd _).append (look.listFlatMap
    (f := fun p e => wires e.1 p.2 left ++ wires e.2 p.2 right)
    ((poly_wires (PolyRaw.snd.comp .fst) hk _).append (poly_wires (PolyRaw.snd.comp .snd) hk _)))

-- The unary word of a graph, and the instance with binary edges that `convF` makes of it.
private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

-- One entry for each block. The word has at least as many bits as the graph has vertices.
private def slots (p : Input) : List Bool := p.1 ++ p.2.2.1.map fun _ => true

private def instanceOf (p : Input) : MonopolarGraphRecognitionInstance :=
  (14 * (slots p).length, edges (slots p).length p.2.2.1)

private theorem poly_instanceOf : PolyRaw instanceOf := by
  have he : PolyRaw fun p : Input => p.2.2.1 := PolyRaw.snd.comp (PolyRaw.snd.comp .fst)
  have hs : PolyRaw slots := PolyRaw.fst.append (he.listMap (f := fun _ _ => true) (.const true))
  have hn : PolyRaw fun p : Input => 14 * (slots p).length :=
    ((PolyRaw.const 14).pair (hs.comp .length)).comp BinaryNatArith.natMul_raw
  have hc : PolyRaw fun q : Input × ℕ => cell q.1.2.2.1 q.2 :=
    ((PolyRaw.fst.comp he).pair .snd).comp poly_cell
  have hE : PolyRaw fun p : Input => (List.range (slots p).length).flatMap (cell p.2.2.1) :=
    (hs.comp .rangeLength).listFlatMap (f := fun p : Input => cell p.2.2.1) hc
  exact (hn.pair hE).congr fun _ => rfl

private theorem instanceOf_iff {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (instanceOf (encodeE n es, target n es)) ∧
        MonopolarGraphRecognitionFeasible (instanceOf (encodeE n es, target n es)) ↔
      (edgeGraph n es).Colorable 3 := by
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => by
      obtain ⟨-, h₁, h₂, h₃, -⟩ :=
        (gad_good n es n le_rfl fun e he => ⟨(hb e he).1, (hb e he).2.1⟩).2 e he
      exact ⟨h₁, h₂, h₃⟩
  -- Without loops, every source edge takes at least three bits of the unary word.
  have hn : n + 3 * es.length ≤ (encodeE n es).length := by
    have := List.length_nsmul_le_sum (es.map fun e => e.1 + (1 + (e.2 + 1))) 3 (by
      simp only [List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      have := hb e he
      omega)
    simp [encodeE, List.length_flatMap] at this ⊢
    omega
  let p : Input := (encodeE n es, target n es)
  have hp : (slots p).length = (encodeE n es).length + (gad n es).length := by
    simp [slots, p, target]
  have hB : ∀ e ∈ gad n es, e.1 < (slots p).length ∧ e.2 < (slots p).length := fun e he => by
    have := hg e he
    omega
  rw [← colorable_target_iff hb]
  refine Iff.trans ?_ (colorable_iff_exists_colProper hg).symm
  exact ⟨fun h => coloring_of_monopolar hB (by omega) h.2,
    fun ⟨_, hf⟩ => ⟨wellFormed_edges hB, monopolar_of_coloring hf⟩⟩

/-- **SAT reduces to MONOPOLAR GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Farrugia (2004), Theorem 2; ISGCI, class `gc_1272`. -/
public theorem satDec_polyManyOneRed_monopolarGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monopolarGraphRecognitionDec := by
  obtain ⟨F, hF, hFe⟩ := poly_instanceOf
  refine ⟨_, isPolyTime_reduceCol.comp ((FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
      GraphColoring.Transducer.isPolyTime_convF).comp hF), fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    ← PolyRaw.encode_pair, hFe, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, ← instanceOf_iff hb]
  simp only [monopolarGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
