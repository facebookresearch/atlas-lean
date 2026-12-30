/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSet.Incidence
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to DOMINATING SET on (C_4, …, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs

The reduction runs from VERTEX COVER through the incidence instance of DOMINATING SET
(`MetaMathlibExt.Complexity.NPComplete.DominatingSet.incidenceInstance`). A DOMINATING SET
instance on `n` vertices with `m ≥ 1` edges `e_0, …, e_{m-1}` becomes the following graph. Each
vertex `v` becomes a path on `3 m - 2` vertices, whose positions `0, 3, …, 3 (m - 1)` are the
copies of `v`; each edge `e_j = (a, b)` becomes a path with three inner vertices from the copy
`3 j` of `a` to the copy `3 j` of `b`. The bound grows by `n (m - 1) + m`. Every vertex has degree
at most three, only copies have degree three, no two copies are adjacent or share a neighbour,
and every cycle has more than eight vertices, so the graph lies in the class.

The construction and its proofs are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)

/-! ### The construction -/

-- The number of vertices of the path of one vertex.
private def len (m : ℕ) : ℕ := 3 * m - 2

-- The edges of the paths of the vertices: `L v + p` is the position `p` of the path of `v`.
private def pathEdges (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range (len m - 1)).map fun p =>
    (len m * v + p, len m * v + p + 1)

-- The edges of the paths of the edges: `n L + 3 j + t` is the inner vertex `t` of edge `j`.
private def chainEdges (n m : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.zipIdx.flatMap fun q =>
    [(len m * q.1.1 + 3 * q.2, n * len m + 3 * q.2),
      (n * len m + 3 * q.2, n * len m + 3 * q.2 + 1),
      (n * len m + 3 * q.2 + 1, n * len m + 3 * q.2 + 2),
      (len m * q.1.2 + 3 * q.2, n * len m + 3 * q.2 + 2)]

-- The instance built from a DOMINATING SET instance.
private def build (i : DominatingSetInstance) : DominatingSetInstance :=
  (i.1 * len i.2.1.length + i.2.1.length * 3,
    pathEdges i.1 i.2.1.length ++ chainEdges i.1 i.2.1.length i.2.1,
    i.2.2 + i.1 * (i.2.1.length - 1) + i.2.1.length)

private def Ordered (n : ℕ) (E : List (ℕ × ℕ)) : Prop := ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n

/-! ### Numbering -/

private theorem coord_inj {L v w p q : ℕ} (hp : p < L) (hq : q < L)
    (h : p + L * v = q + L * w) : v = w ∧ p = q := by
  have hL : 0 < L := by omega
  have h1 : (p + L * v) / L = v := by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hp, Nat.zero_add]
  have h2 : (q + L * w) / L = w := by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hq, Nat.zero_add]
  have hv : v = w := by rw [← h1, h, h2]
  subst hv
  exact ⟨rfl, by omega⟩

private theorem coord_lt {L v n p : ℕ} (hp : p < L) (hv : v < n) : p + L * v < n * L := by
  have h : L * (v + 1) ≤ L * n := Nat.mul_le_mul_left L hv
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm L n] at h
  omega

private theorem mem_pathEdges {n m s t : ℕ} : (s, t) ∈ pathEdges n m ↔
    ∃ v < n, ∃ p, p + 1 < len m ∧ s = p + len m * v ∧ t = s + 1 := by
  simp only [pathEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, p, hp, rfl, rfl⟩
    exact ⟨v, hv, p, by omega, by ring, by ring⟩
  · rintro ⟨v, hv, p, hp, rfl, rfl⟩
    exact ⟨v, hv, p, by omega, by ring, by ring⟩

private theorem mem_chainEdges {n m s t : ℕ} {E : List (ℕ × ℕ)} : (s, t) ∈ chainEdges n m E ↔
    ∃ j, ∃ hj : j < E.length,
      (s = 3 * j + len m * (E[j]).1 ∧ t = n * len m + (0 + 3 * j)) ∨
      (s = n * len m + (0 + 3 * j) ∧ t = n * len m + (1 + 3 * j)) ∨
      (s = n * len m + (1 + 3 * j) ∧ t = n * len m + (2 + 3 * j)) ∨
      (s = 3 * j + len m * (E[j]).2 ∧ t = n * len m + (2 + 3 * j)) := by
  simp only [chainEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
    or_false]
  constructor
  · rintro ⟨⟨e, j⟩, hm, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hm
    dsimp only at h hj he
    subst he
    refine ⟨j, hj, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by ring, by ring⟩
    · exact Or.inr (Or.inl ⟨by ring, by ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by ring, by ring⟩))
  · rintro ⟨j, hj, h⟩
    refine ⟨(E[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), ?_⟩
    dsimp only
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by ring, by ring⟩
    · exact Or.inr (Or.inl ⟨by ring, by ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by ring, by ring⟩))

/-! ### The graph in coordinates -/

-- A vertex: a position on the path of a vertex, or an inner vertex of the path of an edge.
private abbrev Vtx (n m : ℕ) := (Fin n × Fin (len m)) ⊕ (Fin m × Fin 3)

-- The number of a vertex in the built instance.
private def num (n m : ℕ) : Vtx n m → ℕ
  | .inl (v, p) => p.val + len m * v.val
  | .inr (j, t) => n * len m + (t.val + 3 * j.val)

private def toFin (n m : ℕ) : Vtx n m ≃ Fin (n * len m + m * 3) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private theorem toFin_val (n m : ℕ) (x : Vtx n m) : (toFin n m x).val = num n m x := by
  rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> rfl

-- The edges, each from its smaller to its larger number.
private def Fwd (n : ℕ) (E : List (ℕ × ℕ)) : Vtx n E.length → Vtx n E.length → Prop
  | .inl (v, p), .inl (w, q) => v = w ∧ q.val = p.val + 1
  | .inl (v, p), .inr (j, t) => p.val = 3 * j.val ∧
      (t.val = 0 ∧ (E.get j).1 = v.val ∨ t.val = 2 ∧ (E.get j).2 = v.val)
  | .inr _, .inl _ => False
  | .inr (j, t), .inr (k, s) => j = k ∧ s.val = t.val + 1

private theorem mem_edges_iff {n : ℕ} {E : List (ℕ × ℕ)} (hE : Ordered n E)
    (x y : Vtx n E.length) :
    (num n E.length x, num n E.length y) ∈ pathEdges n E.length ++ chainEdges n E.length E ↔
      Fwd n E x y := by
  have hL : len E.length = 3 * E.length - 2 := rfl
  rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> rcases y with ⟨w, q⟩ | ⟨k, s⟩ <;>
    simp only [num, Fwd, List.mem_append, mem_pathEdges, mem_chainEdges]
  · have hp := p.isLt
    have hq := q.isLt
    have hx := coord_lt p.isLt v.isLt
    have hy := coord_lt q.isLt w.isLt
    constructor
    · rintro (⟨v0, -, r, hr, h1, h2⟩ | ⟨j0, hj0, h | h | h | h⟩)
      · obtain ⟨rfl, h3⟩ := coord_inj (L := len E.length) p.isLt (by omega) h1
        have h4 : q.val + len E.length * w.val = (r + 1) + len E.length * v.val := by
          omega
        obtain ⟨h5, h6⟩ := coord_inj (L := len E.length) q.isLt (by omega) h4
        exact ⟨Fin.ext h5.symm, by omega⟩
      all_goals omega
    · rintro ⟨rfl, h⟩
      exact Or.inl ⟨v.val, v.isLt, p.val, by omega, rfl, by omega⟩
  · have hp := p.isLt
    have hx := coord_lt p.isLt v.isLt
    constructor
    · rintro (⟨v0, hv0, r, hr, h1, h2⟩ | ⟨j0, hj0, h | h | h | h⟩)
      · have := coord_lt (L := len E.length) (show r + 1 < len E.length by omega) hv0
        omega
      · obtain ⟨h1, h2⟩ := h
        have hj : k.val = j0 := by omega
        subst hj
        obtain ⟨h3, h4⟩ := coord_inj (L := len E.length) p.isLt (by omega)
          (show p.val + len E.length * v.val = 3 * k.val + len E.length * (E[k.val]).1 by omega)
        exact ⟨h4, Or.inl ⟨by omega, by simp [h3]⟩⟩
      · omega
      · omega
      · obtain ⟨h1, h2⟩ := h
        have hj : k.val = j0 := by omega
        subst hj
        obtain ⟨h3, h4⟩ := coord_inj (L := len E.length) p.isLt (by omega)
          (show p.val + len E.length * v.val = 3 * k.val + len E.length * (E[k.val]).2 by omega)
        exact ⟨h4, Or.inr ⟨by omega, by simp [h3]⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · refine Or.inr ⟨k.val, k.isLt, Or.inl ⟨?_, by omega⟩⟩
        simp only [List.get_eq_getElem] at h3
        rw [h3]
        omega
      · refine Or.inr ⟨k.val, k.isLt, Or.inr (Or.inr (Or.inr ⟨?_, by omega⟩))⟩
        simp only [List.get_eq_getElem] at h3
        rw [h3]
        omega
  · have hq := q.isLt
    have hy := coord_lt q.isLt w.isLt
    simp only [iff_false, not_or, not_exists, not_and]
    refine ⟨fun v0 _ r hr h1 _ => by omega, fun j0 hj0 => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      intro h <;> omega
  · constructor
    · rintro (⟨v0, hv0, r, hr, h1, h2⟩ | ⟨j0, hj0, h | h | h | h⟩)
      · have := coord_lt (L := len E.length) (show r < len E.length by omega) hv0
        omega
      · have := coord_lt (L := len E.length) (show 3 * j0 < len E.length by omega)
          (lt_trans (hE _ (List.getElem_mem hj0)).1 (hE _ (List.getElem_mem hj0)).2)
        omega
      · exact ⟨Fin.ext (by omega), by omega⟩
      · exact ⟨Fin.ext (by omega), by omega⟩
      · have := coord_lt (L := len E.length) (show 3 * j0 < len E.length by omega)
          (hE _ (List.getElem_mem hj0)).2
        omega
    · rintro ⟨rfl, h⟩
      refine Or.inr ⟨j.val, j.isLt, ?_⟩
      have ht := t.isLt
      have hs := s.isLt
      rcases Nat.lt_or_ge t.val 1 with h1 | h1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

-- The built graph, in coordinates.
private def gadget (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Vtx n E.length) where
  Adj x y := Fwd n E x y ∨ Fwd n E y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> simp [Fwd] at h⟩

private theorem build_adj {n K : ℕ} {E : List (ℕ × ℕ)} (hE : Ordered n E)
    (x y : Vtx n E.length) :
    (Graph (build (n, E, K))).Adj (toFin n E.length x) (toFin n E.length y) ↔
      (gadget n E).Adj x y := by
  have key : ∀ a b : Fin (build (n, E, K)).1, (Graph (build (n, E, K))).Adj a b ↔ a ≠ b ∧
      ((a.val, b.val) ∈ pathEdges n E.length ++ chainEdges n E.length E ∨
        (b.val, a.val) ∈ pathEdges n E.length ++ chainEdges n E.length E) :=
    fun a b => SimpleGraph.fromRel_adj _ _ _
  refine (key (toFin n E.length x) (toFin n E.length y)).trans ?_
  rw [toFin_val, toFin_val, mem_edges_iff hE, mem_edges_iff hE]
  refine ⟨fun h => h.2, fun h => ⟨fun he => ?_, h⟩⟩
  obtain rfl := (toFin n E.length).injective he
  exact (gadget n E).irrefl h

private def buildIso {n K : ℕ} {E : List (ℕ × ℕ)} (hE : Ordered n E) :
    gadget n E ≃g Graph (build (n, E, K)) :=
  ⟨toFin n E.length, build_adj hE _ _⟩

/-! ### Neighbourhoods in the gadget -/

-- Which neighbour: the one before, the one after, or the one across.
private def slot {n m : ℕ} : Vtx n m → Vtx n m → Fin 3
  | .inl (_, p), .inl (_, q) => if q.val < p.val then 0 else 1
  | .inr (_, t), .inr (_, s) => if s.val < t.val then 0 else 1
  | _, _ => 2

-- The copies: the positions `3 j` of the paths of the vertices.
private def IsCopy {n m : ℕ} : Vtx n m → Prop
  | .inl (_, p) => p.val % 3 = 0
  | .inr _ => False

section Gadget

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem slot_inj (hE : Ordered n E) {x y z : Vtx n E.length}
    (hy : (gadget n E).Adj x y) (hz : (gadget n E).Adj x z) (h : slot x y = slot x z) :
    y = z := by
  rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> rcases y with ⟨w, q⟩ | ⟨k, s⟩ <;>
    rcases z with ⟨w', q'⟩ | ⟨k', s'⟩ <;>
    simp only [gadget, Fwd, slot, List.get_eq_getElem, or_false, false_or] at hy hz h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.ext_iff]
  · split_ifs at h <;> simp at h <;> omega
  · split_ifs at h <;> simp at h
  · split_ifs at h <;> simp at h
  · have hk : k = k' := Fin.ext (by omega)
    subst hk
    have hne := (hE _ (List.getElem_mem k.isLt)).1
    omega
  · have hne := (hE _ (List.getElem_mem j.isLt)).1
    omega
  · split_ifs at h <;> simp at h
  · split_ifs at h <;> simp at h
  · split_ifs at h <;> simp at h <;> omega

private theorem slots_cover (hE : Ordered n E) {x a b c : Vtx n E.length}
    (ha : (gadget n E).Adj x a) (hb : (gadget n E).Adj x b) (hc : (gadget n E).Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ s : Fin 3, s = slot x a ∨ s = slot x b ∨ s = slot x c := by
  have h1 : slot x a ≠ slot x b := fun h => hab (slot_inj hE ha hb h)
  have h2 : slot x a ≠ slot x c := fun h => hac (slot_inj hE ha hc h)
  have h3 : slot x b ≠ slot x c := fun h => hbc (slot_inj hE hb hc h)
  revert h1 h2 h3
  generalize slot x a = i
  generalize slot x b = i'
  generalize slot x c = i''
  decide +revert

-- A vertex with three distinct neighbours is a copy.
private theorem copy_of_three (hE : Ordered n E) {x a b c : Vtx n E.length}
    (ha : (gadget n E).Adj x a) (hb : (gadget n E).Adj x b) (hc : (gadget n E).Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsCopy x := by
  have cover := slots_cover hE ha hb hc hab hac hbc
  have get : ∀ s : Fin 3, ∃ y, (gadget n E).Adj x y ∧ slot x y = s := fun s => by
    rcases cover s with h | h | h
    exacts [⟨a, ha, h.symm⟩, ⟨b, hb, h.symm⟩, ⟨c, hc, h.symm⟩]
  obtain ⟨y0, hy0, hs0⟩ := get 0
  obtain ⟨y1, hy1, hs1⟩ := get 1
  obtain ⟨y2, hy2, hs2⟩ := get 2
  rcases x with ⟨v, p⟩ | ⟨j, t⟩
  · rcases y2 with ⟨w, q⟩ | ⟨k, s⟩
    · simp only [slot] at hs2
      split_ifs at hs2 <;> simp at hs2
    · simp only [gadget, Fwd, or_false] at hy2
      simp only [IsCopy]
      omega
  · exfalso
    rcases y2 with ⟨w, q⟩ | ⟨k, s⟩
    swap
    · simp only [slot] at hs2
      split_ifs at hs2 <;> simp at hs2
    rcases y0 with ⟨w0, q0⟩ | ⟨k0, s0⟩
    · simp [slot] at hs0
    rcases y1 with ⟨w1, q1⟩ | ⟨k1, s1⟩
    · simp [slot] at hs1
    simp only [slot] at hs0 hs1
    split_ifs at hs0 hs1 with h0 h1 <;> simp at hs0 hs1
    simp only [gadget, Fwd, false_or] at hy0 hy1 hy2
    omega

-- No vertex has four distinct neighbours.
private theorem not_four (hE : Ordered n E) {x a b c d : Vtx n E.length}
    (ha : (gadget n E).Adj x a) (hb : (gadget n E).Adj x b) (hc : (gadget n E).Adj x c)
    (hd : (gadget n E).Adj x d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  rcases slots_cover hE ha hb hc hab hac hbc (slot x d) with h | h | h
  · exact had (slot_inj hE ha hd h.symm)
  · exact hbd (slot_inj hE hb hd h.symm)
  · exact hcd (slot_inj hE hc hd h.symm)

private theorem copy_not_adj {x y : Vtx n E.length} (hx : IsCopy x) (hy : IsCopy y) :
    ¬ (gadget n E).Adj x y := by
  rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> rcases y with ⟨w, q⟩ | ⟨k, s⟩ <;>
    simp only [IsCopy] at hx hy
  simp only [gadget, Fwd]
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega

-- No vertex has two distinct copies as neighbours.
private theorem one_copy_nbr (hE : Ordered n E) {z x y : Vtx n E.length}
    (hx : (gadget n E).Adj z x) (hy : (gadget n E).Adj z y) (cx : IsCopy x) (cy : IsCopy y) :
    x = y := by
  apply slot_inj hE hx hy
  rcases z with ⟨v, p⟩ | ⟨j, t⟩ <;> rcases x with ⟨w, q⟩ | ⟨k, s⟩ <;>
    rcases y with ⟨w', q'⟩ | ⟨k', s'⟩ <;> simp only [IsCopy] at cx cy <;>
    simp only [gadget, Fwd, slot, false_or] at hx hy ⊢
  split_ifs <;> simp <;> omega

private theorem gadget_not_k14 (hE : Ordered n E) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (gadget n E) := by
  rintro ⟨e⟩
  have adj (i : Fin 4) : (gadget n E).Adj (e (.inl 0)) (e (.inr i)) :=
    e.map_adj_iff.mpr (by simp)
  have ne (i j : Fin 4) (h : i ≠ j) : e (.inr i) ≠ e (.inr j) :=
    fun h' => h (Sum.inr_injective (e.injective h'))
  exact not_four hE (adj 0) (adj 1) (adj 2) (adj 3) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))

private theorem gadget_not_H (hE : Ordered n E) : ¬ graphH.IsIndContained (gadget n E) := by
  rintro ⟨e⟩
  have adj (a b : Fin 6) (h : graphH.Adj a b) : (gadget n E).Adj (e a) (e b) := e.map_adj_iff.mpr h
  have ne (a b : Fin 6) (h : a ≠ b) : e a ≠ e b := fun h' => h (e.injective h')
  have hH : ∀ a b : Fin 6, graphH.Adj a b ↔ a ≠ b ∧ ((a.val, b.val) ∈
      [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)] ∨ (b.val, a.val) ∈
      [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)]) := fun a b => SimpleGraph.fromRel_adj _ _ _
  have c1 := copy_of_three hE (adj 1 0 ((hH _ _).mpr (by decide)))
    (adj 1 2 ((hH _ _).mpr (by decide))) (adj 1 4 ((hH _ _).mpr (by decide)))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  have c4 := copy_of_three hE (adj 4 3 ((hH _ _).mpr (by decide)))
    (adj 4 5 ((hH _ _).mpr (by decide))) (adj 4 1 ((hH _ _).mpr (by decide)))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  exact copy_not_adj c1 c4 (adj 1 4 ((hH _ _).mpr (by decide)))

private theorem gadget_not_X85 (hE : Ordered n E) : ¬ graphX85.IsIndContained (gadget n E) := by
  rintro ⟨e⟩
  have adj (a b : Fin 7) (h : graphX85.Adj a b) : (gadget n E).Adj (e a) (e b) :=
    e.map_adj_iff.mpr h
  have ne (a b : Fin 7) (h : a ≠ b) : e a ≠ e b := fun h' => h (e.injective h')
  have hX : ∀ a b : Fin 7, graphX85.Adj a b ↔ a ≠ b ∧ ((a.val, b.val) ∈
      [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (3, 6)] ∨ (b.val, a.val) ∈
      [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (3, 6)]) := fun a b => SimpleGraph.fromRel_adj _ _ _
  have c1 := copy_of_three hE (adj 1 0 ((hX _ _).mpr (by decide)))
    (adj 1 2 ((hX _ _).mpr (by decide))) (adj 1 5 ((hX _ _).mpr (by decide)))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  have c3 := copy_of_three hE (adj 3 2 ((hX _ _).mpr (by decide)))
    (adj 3 4 ((hX _ _).mpr (by decide))) (adj 3 6 ((hX _ _).mpr (by decide)))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  exact ne 1 3 (by decide) (one_copy_nbr hE (adj 2 1 ((hX _ _).mpr (by decide)))
    (adj 2 3 ((hX _ _).mpr (by decide))) c1 c3)

/-! ### No short cycles -/

private abbrev pv {m : ℕ} (v : Fin n) (p : ℕ) (h : p < len m) : Vtx n m := .inl (v, ⟨p, h⟩)

private abbrev cv {m : ℕ} (j : Fin m) (t : ℕ) (h : t < 3) : Vtx n m := .inr (j, ⟨t, h⟩)

private theorem adj_pp {v : Fin n} {p q : ℕ} {hp : p < len E.length} {hq : q < len E.length}
    (h : q = p + 1 ∨ p = q + 1) : (gadget n E).Adj (pv v p hp) (pv v q hq) := by
  rcases h with h | h
  exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]

private theorem adj_cc {j : Fin E.length} {t s : ℕ} {ht : t < 3} {hs : s < 3}
    (h : s = t + 1 ∨ t = s + 1) : (gadget n E).Adj (cv (n := n) j t ht) (cv j s hs) := by
  rcases h with h | h
  exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]

private theorem adj_pc {v : Fin n} {j : Fin E.length} {t q : ℕ} {hq : q < len E.length}
    {ht : t < 3} (h : q = 3 * j.val ∧
      (t = 0 ∧ (E.get j).1 = v.val ∨ t = 2 ∧ (E.get j).2 = v.val)) :
    (gadget n E).Adj (pv v q hq) (cv j t ht) := Or.inl h

-- The neighbours of a copy.
private theorem copy_nbr {v : Fin n} {q : ℕ} {hq : q < len E.length} {y : Vtx n E.length}
    (h : (gadget n E).Adj (pv v q hq) y) :
    (∃ h', y = pv v (q + 1) h') ∨ (∃ h', y = pv v (q - 1) h' ∧ 1 ≤ q) ∨
      (∃ (j : Fin E.length) (t : ℕ) (ht : t < 3), y = cv j t ht ∧ q = 3 * j.val ∧
        (t = 0 ∧ (E.get j).1 = v.val ∨ t = 2 ∧ (E.get j).2 = v.val)) := by
  rcases y with ⟨w, r⟩ | ⟨j, t⟩
  · simp only [gadget, Fwd] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine Or.inl ⟨by omega, ?_⟩
      simp only [pv, Sum.inl.injEq, Prod.mk.injEq, true_and]
      ext
      simp [h]
    · refine Or.inr (Or.inl ⟨by omega, ?_, by omega⟩)
      simp only [pv, Sum.inl.injEq, Prod.mk.injEq, true_and]
      ext
      simp only
      omega
  · simp only [gadget, Fwd, or_false] at h
    exact Or.inr (Or.inr ⟨j, t.val, t.isLt, rfl, h⟩)

private theorem gadget_not_cycle (hE : Ordered n E) {k : ℕ} (h3 : 3 ≤ k) (h8 : k ≤ 8) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained (gadget n E) := by
  rintro ⟨e⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  have hL : len E.length = 3 * E.length - 2 := rfl
  let I : Vtx n E.length → Prop := fun x => ∃ a, e a = x
  have closed : ∀ x, I x → ∃ y z, I y ∧ I z ∧ y ≠ z ∧ (gadget n E).Adj x y ∧
      (gadget n E).Adj x z := by
    rintro _ ⟨a, rfl⟩
    refine ⟨e (a + 1), e (a - 1), ⟨_, rfl⟩, ⟨_, rfl⟩, fun h => ?_, e.map_adj_iff.mpr ?_,
      e.map_adj_iff.mpr ?_⟩
    · have h2 : (a + 1) - (a - 1) = 1 + 1 := by abel
      rw [e.injective h, sub_self] at h2
      have h2 := congrArg Fin.val h2
      rw [Fin.val_add, Fin.val_zero] at h2
      simp only [Fin.val_one, Nat.reduceAdd] at h2
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · rw [SimpleGraph.cycleGraph_adj']
      right
      simp
    · rw [SimpleGraph.cycleGraph_adj']
      left
      simp
  have card : ∀ l : List (Vtx n E.length), l.Nodup → (∀ x ∈ l, I x) → l.length ≤ k + 3 := by
    classical
    intro l hl hI
    have hsub : l.toFinset ⊆ Finset.univ.image e := by
      intro x hx
      obtain ⟨a, rfl⟩ := hI x (List.mem_toFinset.mp hx)
      simp
    have h := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hl] at h
    exact h.trans (Finset.card_image_le.trans (by simp))
  have closure : ∀ x y, I x → ¬ IsCopy x → (gadget n E).Adj x y → I y := by
    intro x y hx hc hxy
    obtain ⟨y1, y2, h1, h2, h12, a1, a2⟩ := closed x hx
    by_contra hy
    exact hc (copy_of_three hE hxy a1 a2 (fun h => hy (h ▸ h1)) (fun h => hy (h ▸ h2)) h12)
  have pstep : ∀ (v : Fin n) (p : ℕ) (hp : p < len E.length) (h3 : p % 3 ≠ 0),
      I (pv v p hp) → I (pv v (p + 1) (by omega)) ∧ I (pv v (p - 1) (by omega)) := by
    intro v p hp h3 hI
    have hc : ¬ IsCopy (pv (m := E.length) v p hp) := h3
    exact ⟨closure _ _ hI hc (adj_pp (Or.inl rfl)), closure _ _ hI hc (adj_pp (Or.inr (by omega)))⟩
  have chain_all : ∀ (j : Fin E.length) (t : ℕ) (ht : t < 3), I (cv j t ht) →
      I (cv j 0 (by omega)) ∧ I (cv j 1 (by omega)) ∧ I (cv j 2 (by omega)) ∧
      I (pv ⟨(E.get j).1, lt_trans (hE _ (List.get_mem E j)).1 (hE _ (List.get_mem E j)).2⟩
        (3 * j.val) (by omega)) ∧
      I (pv ⟨(E.get j).2, (hE _ (List.get_mem E j)).2⟩ (3 * j.val) (by omega)) := by
    intro j t ht hI
    have nc : ∀ s (hs : s < 3), ¬ IsCopy (cv (n := n) j s hs) := fun _ _ h => h
    have h1 : I (cv j 1 (by omega)) := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact closure _ _ hI (nc _ _) (adj_cc (Or.inl rfl))
      · exact hI
      · exact closure _ _ hI (nc _ _) (adj_cc (Or.inr rfl))
    have h0 : I (cv j 0 (by omega)) := closure _ _ h1 (nc _ _) (adj_cc (Or.inr rfl))
    have h2 : I (cv j 2 (by omega)) := closure _ _ h1 (nc _ _) (adj_cc (Or.inl rfl))
    exact ⟨h0, h1, h2, closure _ _ h0 (nc _ _) (adj_pc ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm,
      closure _ _ h2 (nc _ _) (adj_pc ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm⟩
  -- Nine distinct vertices on the cycle are too many.
  have nine : ∀ l : List (Vtx n E.length), l.Nodup → (∀ x ∈ l, I x) → 9 ≤ l.length → False :=
    fun l hl hI h9 => by have := card l hl hI; omega
  -- A copy on the cycle has a neighbour on its own path on the cycle.
  have copy_path : ∀ (u : Fin n) (q : ℕ) (hq : q < len E.length), q % 3 = 0 → I (pv u q hq) →
      (∃ h, I (pv u (q + 1) h)) ∨ (∃ h, I (pv u (q - 1) h) ∧ 1 ≤ q) := by
    intro u q hq h3 hI
    obtain ⟨y1, y2, hy1, hy2, h12, a1, a2⟩ := closed _ hI
    rcases copy_nbr a1 with ⟨b1, rfl⟩ | ⟨b1, rfl, hq1⟩ | ⟨j1, t1, ht1, rfl, hj1, hs1⟩
    · exact Or.inl ⟨b1, hy1⟩
    · exact Or.inr ⟨b1, hy1, hq1⟩
    rcases copy_nbr a2 with ⟨b2, rfl⟩ | ⟨b2, rfl, hq2⟩ | ⟨j2, t2, ht2, rfl, hj2, hs2⟩
    · exact Or.inl ⟨b2, hy2⟩
    · exact Or.inr ⟨b2, hy2, hq2⟩
    exfalso
    have hj : j1 = j2 := Fin.ext (by omega)
    subst hj
    have hne := (hE _ (List.get_mem E j1)).1
    apply h12
    simp only [cv, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega
  -- A copy with neighbours on both sides on the cycle.
  have caseLR : ∀ (v : Fin n) (q : ℕ) (hq : q < len E.length) (h3 : q % 3 = 0) (h1 : 1 ≤ q)
      (h2 : q + 1 < len E.length), I (pv v q hq) → I (pv v (q - 1) (by omega)) →
      I (pv v (q + 1) h2) → False := by
    intro v q hq h3 h1 h2 hc hl hr
    have l2 := (pstep v (q - 1) (by omega) (by omega) hl).2
    have l3 := (pstep v (q - 1 - 1) (by omega) (by omega) l2).2
    have r2 := (pstep v (q + 1) (by omega) (by omega) hr).1
    have r3 := (pstep v (q + 1 + 1) (by omega) (by omega) r2).1
    obtain ⟨y1, y2, hy1, hy2, h12, a1, a2⟩ := closed _ r3
    obtain ⟨z, hz, az, hzne⟩ : ∃ z, I z ∧ (gadget n E).Adj (pv v (q + 1 + 1 + 1) (by omega)) z ∧
        z ≠ pv v (q + 1 + 1) (by omega) := by
      by_cases h : y1 = pv v (q + 1 + 1) (by omega)
      · exact ⟨y2, hy2, a2, fun h' => h12 (h.trans h'.symm)⟩
      · exact ⟨y1, hy1, a1, h⟩
    rcases copy_nbr az with ⟨b, rfl⟩ | ⟨b, rfl, -⟩ | ⟨j, t, ht, rfl, hj, hs⟩
    · have r5 := (pstep v (q + 1 + 1 + 1 + 1) b (by omega) hz).1
      refine nine [pv v (q - 1 - 1 - 1) (by omega), pv v (q - 1 - 1) (by omega),
        pv v (q - 1) (by omega), pv v q hq, pv v (q + 1) (by omega), pv v (q + 1 + 1) (by omega),
        pv v (q + 1 + 1 + 1) (by omega), pv v (q + 1 + 1 + 1 + 1) b,
        pv v (q + 1 + 1 + 1 + 1 + 1) (by omega)] ?_ ?_ (by simp)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, pv, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
        repeat' apply And.intro
        all_goals first | omega | exact not_false
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
    · exact hzne rfl
    · have hc1 := (chain_all j t ht hz).2.1
      refine nine [pv v (q - 1 - 1 - 1) (by omega), pv v (q - 1 - 1) (by omega),
        pv v (q - 1) (by omega), pv v q hq, pv v (q + 1) (by omega), pv v (q + 1 + 1) (by omega),
        pv v (q + 1 + 1 + 1) (by omega), cv j t ht, cv j 1 (by omega)] ?_ ?_ (by simp)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, pv, cv, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          Prod.mk.injEq, Fin.mk.injEq, true_and, not_false_eq_true, and_self]
        repeat' apply And.intro
        all_goals omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- A copy with a neighbour across and one on its own path, on the cycle.
  have caseC : ∀ (v : Fin n) (j : Fin E.length) (t : ℕ) (ht : t < 3)
      (hq : 3 * j.val < len E.length),
      (t = 0 ∧ (E.get j).1 = v.val ∨ t = 2 ∧ (E.get j).2 = v.val) →
      I (pv v (3 * j.val) hq) → I (cv j t ht) →
      ((∃ h, I (pv v (3 * j.val + 1) h)) ∨ (∃ h, I (pv v (3 * j.val - 1) h) ∧ 1 ≤ 3 * j.val)) →
      False := by
    intro v j t ht hq hs hc hct hside
    obtain ⟨c0, c1, c2, ia, ib⟩ := chain_all j t ht hct
    have hne := (hE _ (List.get_mem E j)).1
    obtain ⟨u, huv, hu⟩ : ∃ u : Fin n, u ≠ v ∧ I (pv u (3 * j.val) hq) := by
      rcases hs with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, fun h' => by simp only [Fin.ext_iff] at h'; omega, ib⟩
      · exact ⟨_, fun h' => by simp only [Fin.ext_iff] at h'; omega, ia⟩
    have huv' : v ≠ u := Ne.symm huv
    have hcv : ∀ (a b : ℕ) (ha : a < len E.length) (hb : b < len E.length),
        pv (m := E.length) v a ha ≠ pv u b hb := by
      intro a b ha hb h
      simp only [pv, Sum.inl.injEq, Prod.mk.injEq] at h
      exact huv' h.1
    have side : ∃ (a1 a2 a3 : ℕ) (h1 : a1 < len E.length) (h2 : a2 < len E.length)
        (h3 : a3 < len E.length), I (pv v a1 h1) ∧ I (pv v a2 h2) ∧ I (pv v a3 h3) ∧
        ((a1 = 3 * j.val + 1 ∧ a2 = 3 * j.val + 2 ∧ a3 = 3 * j.val + 3) ∨
          (a1 + 1 = 3 * j.val ∧ a2 + 2 = 3 * j.val ∧ a3 + 3 = 3 * j.val)) := by
      rcases hside with ⟨hr, r⟩ | ⟨hl, l, hl1⟩
      · have r2 := (pstep v _ hr (by omega) r).1
        have r3 := (pstep v _ _ (by omega) r2).1
        exact ⟨_, _, _, _, _, _, r, r2, r3, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have l2 := (pstep v _ hl (by omega) l).2
        have l3 := (pstep v _ _ (by omega) l2).2
        exact ⟨_, _, _, _, _, _, l, l2, l3, Or.inr ⟨by omega, by omega, by omega⟩⟩
    obtain ⟨a1, a2, a3, h1, h2, h3, i1, i2, i3, ha⟩ := side
    obtain ⟨b, hb, w, hbq⟩ : ∃ (b : ℕ) (hb : b < len E.length), I (pv u b hb) ∧
        (b = 3 * j.val + 1 ∨ b + 1 = 3 * j.val) := by
      rcases copy_path u (3 * j.val) hq (by omega) hu with ⟨hw, w⟩ | ⟨hw, w, hw1⟩
      · exact ⟨_, hw, w, Or.inl rfl⟩
      · exact ⟨_, hw, w, Or.inr (by omega)⟩
    refine nine [pv v (3 * j.val) hq, pv v a1 h1, pv v a2 h2, pv v a3 h3, cv j 0 (by omega),
      cv j 1 (by omega), cv j 2 (by omega), pv u (3 * j.val) hq, pv u b hb] ?_ ?_ (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, pv, cv, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        Prod.mk.injEq, Fin.mk.injEq, true_and, not_false_eq_true, and_self, huv',
        false_and]
      repeat' apply And.intro
      all_goals omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- A copy on the cycle.
  obtain ⟨v0, q0, hq0, h03, hc0⟩ : ∃ (v : Fin n) (q : ℕ) (hq : q < len E.length),
      q % 3 = 0 ∧ I (pv v q hq) := by
    rcases hx : e 0 with ⟨v, p⟩ | ⟨j, t⟩
    · have hI : I (pv v p.val p.isLt) := ⟨0, hx⟩
      rcases (show p.val % 3 = 0 ∨ p.val % 3 = 1 ∨ p.val % 3 = 2 by omega) with h | h | h
      · exact ⟨v, p.val, p.isLt, h, hI⟩
      · exact ⟨v, _, _, by omega, (pstep v p.val p.isLt (by omega) hI).2⟩
      · exact ⟨v, _, _, by omega, (pstep v p.val p.isLt (by omega) hI).1⟩
    · have hI : I (cv j t.val t.isLt) := ⟨0, hx⟩
      exact ⟨_, _, _, by omega, (chain_all j t.val t.isLt hI).2.2.2.1⟩
  obtain ⟨y1, y2, hy1, hy2, h12, a1, a2⟩ := closed _ hc0
  rcases copy_nbr a1 with ⟨b1, rfl⟩ | ⟨b1, rfl, hq1⟩ | ⟨j1, t1, ht1, rfl, hj1, hs1⟩ <;>
  rcases copy_nbr a2 with ⟨b2, rfl⟩ | ⟨b2, rfl, hq2⟩ | ⟨j2, t2, ht2, rfl, hj2, hs2⟩
  · exact h12 rfl
  · exact caseLR v0 q0 hq0 h03 hq2 b1 hc0 hy2 hy1
  · subst hj2
    exact caseC v0 j2 t2 ht2 hq0 hs2 hc0 hy2 (Or.inl ⟨b1, hy1⟩)
  · exact caseLR v0 q0 hq0 h03 hq1 b2 hc0 hy1 hy2
  · exact h12 rfl
  · subst hj2
    exact caseC v0 j2 t2 ht2 hq0 hs2 hc0 hy2 (Or.inr ⟨b1, hy1, hq1⟩)
  · subst hj1
    exact caseC v0 j1 t1 ht1 hq0 hs1 hc0 hy1 (Or.inl ⟨b2, hy2⟩)
  · subst hj1
    exact caseC v0 j1 t1 ht1 hq0 hs1 hc0 hy1 (Or.inr ⟨b2, hy2, hq2⟩)
  · have hj : j1 = j2 := Fin.ext (by omega)
    subst hj
    have hne := (hE _ (List.get_mem E j1)).1
    apply h12
    simp only [cv, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

end Gadget

/-! ### Dominating sets of the gadget -/

section Dom

variable {n : ℕ} {E : List (ℕ × ℕ)}

-- The vertex or edge whose path a vertex lies on.
private def owner {m : ℕ} : Vtx n m → Fin n ⊕ Fin m
  | .inl (v, _) => .inl v
  | .inr (j, _) => .inr j

private def pos {m : ℕ} : Vtx n m → ℕ
  | .inl (_, p) => p.val
  | .inr _ => 0

private theorem graph_adj {K : ℕ} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem pv_eq {m : ℕ} {v : Fin n} {p q : ℕ} {hp : p < len m} {hq : q < len m}
    (h : p = q) : pv v p hp = pv v q hq := by
  subst h
  rfl

-- The neighbours of an inner vertex of the path of an edge.
private theorem chain_nbr {j : Fin E.length} {t : ℕ} {ht : t < 3} {u : Vtx n E.length}
    (h : (gadget n E).Adj u (cv j t ht)) :
    (∃ s hs, u = cv j s hs ∧ (s = t + 1 ∨ t = s + 1)) ∨
      (∃ (w : Fin n) (q : ℕ) (hq : q < len E.length), u = pv w q hq ∧ q = 3 * j.val ∧
        (t = 0 ∧ (E.get j).1 = w.val ∨ t = 2 ∧ (E.get j).2 = w.val)) := by
  rcases u with ⟨w, q⟩ | ⟨k, s⟩
  · simp only [gadget, Fwd, or_false] at h
    exact Or.inr ⟨w, q.val, q.isLt, rfl, h⟩
  · simp only [gadget, Fwd] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨s.val, s.isLt, rfl, Or.inr h⟩
    · exact Or.inl ⟨s.val, s.isLt, rfl, Or.inl h⟩

-- From a dominating set of the gadget within the bound, a dominating set of the instance.
private theorem dom_reverse (hE : Ordered n E) (hm : 0 < E.length) {K : ℕ}
    (S : Finset (Vtx n E.length)) (hS : ∀ w, w ∈ S ∨ ∃ u ∈ S, (gadget n E).Adj u w)
    (hcard : S.card ≤ K + n * (E.length - 1) + E.length) : DominatingSetFeasible (n, E, K) := by
  classical
  have hL : len E.length = 3 * E.length - 2 := rfl
  let P : Fin n → Finset (Vtx n E.length) := fun v => S.filter fun w => owner w = .inl v
  let C : Fin E.length → Finset (Vtx n E.length) := fun j => S.filter fun w => owner w = .inr j
  have hsum : S.card = ∑ v, (P v).card + ∑ j, (C j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := owner) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), Fintype.sum_sum_type]
  have memP : ∀ {v : Fin n} {p : ℕ} {hp : p < len E.length}, pv v p hp ∈ S →
      pv v p hp ∈ P v := fun h => Finset.mem_filter.mpr ⟨h, rfl⟩
  -- Each group of three positions meets the dominating set.
  have grp : ∀ (v : Fin n) (i : ℕ), i + 1 < E.length → ∃ w ∈ P v, pos w / 3 = i := by
    intro v i hi
    rcases hS (pv v (3 * i + 1) (by omega)) with h | ⟨u, hu, hadj⟩
    · exact ⟨_, memP h, by simp only [pos]; omega⟩
    · rcases copy_nbr hadj.symm with ⟨h', rfl⟩ | ⟨h', rfl, -⟩ | ⟨j, t, ht, rfl, hj, -⟩
      · exact ⟨_, memP hu, by simp only [pos]; omega⟩
      · exact ⟨_, memP hu, by simp only [pos]; omega⟩
      · omega
  have Pcard : ∀ v, E.length - 1 ≤ (P v).card := by
    intro v
    have hsub : Finset.range (E.length - 1) ⊆ (P v).image fun w => pos w / 3 := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨w, hw, hpos⟩ := grp v i (by omega)
      exact Finset.mem_image.mpr ⟨w, hw, hpos⟩
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  have Ccard : ∀ j, 1 ≤ (C j).card := by
    intro j
    rcases hS (cv j 1 (by omega)) with h | ⟨u, hu, hadj⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h, rfl⟩⟩
    · rcases u with ⟨w, q⟩ | ⟨k, s⟩
      · simp only [gadget, Fwd, or_false] at hadj
        omega
      · have hk : k = j := by
          simp only [gadget, Fwd] at hadj
          rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
          exacts [h, h.symm]
        exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hu, by simp only [owner, hk]⟩⟩
  let D : Finset (Fin n) := Finset.univ.filter fun v =>
    E.length ≤ (P v).card ∨ ∃ j : Fin E.length, (E.get j).1 = v.val ∧ 2 ≤ (C j).card
  have hEn : ∀ j : Fin E.length, (E.get j).1 < n := fun j =>
    lt_trans (hE _ (List.get_mem E j)).1 (hE _ (List.get_mem E j)).2
  have notD : ∀ w, w ∉ D → (P w).card < E.length := by
    intro w hw
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hw
    omega
  refine ⟨D, ?_, fun v => ?_⟩
  · have hA : (Finset.univ.filter fun v => E.length ≤ (P v).card).card + n * (E.length - 1) ≤
        ∑ v, (P v).card := by
      rw [Finset.card_filter]
      have h : ∑ _v : Fin n, (E.length - 1) = n * (E.length - 1) := by simp
      rw [← h, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by have := Pcard v; split_ifs <;> omega
    have hB : (Finset.univ.filter fun j : Fin E.length => 2 ≤ (C j).card).card + E.length ≤
        ∑ j, (C j).card := by
      rw [Finset.card_filter]
      have h : ∑ _j : Fin E.length, 1 = E.length := by simp
      calc _ = ∑ j : Fin E.length, ((if 2 ≤ (C j).card then 1 else 0) + 1) := by
            rw [Finset.sum_add_distrib, h]
        _ ≤ _ := ?_
      exact Finset.sum_le_sum fun j _ => by have := Ccard j; split_ifs <;> omega
    have hD : D ⊆ (Finset.univ.filter fun v => E.length ≤ (P v).card) ∪
        (Finset.univ.filter fun j : Fin E.length => 2 ≤ (C j).card).image
          fun j => (⟨(E.get j).1, hEn j⟩ : Fin n) := by
      intro v hv
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with h | ⟨j, hj, h2⟩
      · exact Finset.mem_union_left _ (by simp [h])
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [h2], Fin.ext hj⟩)
    have h1 := (Finset.card_le_card hD).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.univ.filter fun j : Fin E.length =>
      2 ≤ (C j).card) (f := fun j => (⟨(E.get j).1, hEn j⟩ : Fin n))
    change D.card ≤ K
    omega
  -- A vertex outside `D`: its path holds no copy in `S`, and one of its copies is dominated from
  -- the path of an edge.
  have struct : ∀ w : Fin n, (P w).card < E.length →
      (∀ (j : ℕ) (hj : j < E.length), pv w (3 * j) (by omega) ∉ S) ∧
      ∃ (j : Fin E.length) (t : ℕ) (ht : t < 3), cv j t ht ∈ S ∧
        (t = 0 ∧ (E.get j).1 = w.val ∨ t = 2 ∧ (E.get j).2 = w.val) := by
    intro w hw
    have hsub : Finset.range (E.length - 1) ⊆ (P w).image fun x => pos x / 3 := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨x, hx, hpos⟩ := grp w i (by omega)
      exact Finset.mem_image.mpr ⟨x, hx, hpos⟩
    have hle : ((P w).image fun x => pos x / 3).card ≤ (Finset.range (E.length - 1)).card := by
      rw [Finset.card_range]
      exact Finset.card_image_le.trans (by omega)
    have himg := Finset.eq_of_subset_of_card_le hsub hle
    have hinj : Set.InjOn (fun x => pos x / 3) (P w : Set (Vtx n E.length)) := by
      rw [← Finset.card_image_iff]
      apply le_antisymm Finset.card_image_le
      rw [← himg, Finset.card_range]
      omega
    have uniq : ∀ {p q : ℕ} {hp : p < len E.length} {hq : q < len E.length},
        pv w p hp ∈ S → pv w q hq ∈ S → p / 3 = q / 3 → p = q := by
      intro p q hp hq h1 h2 h3
      have := hinj (memP h1) (memP h2) h3
      simpa only [pv, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] using this
    have last : ∀ {hp : 3 * (E.length - 1) < len E.length}, pv w (3 * (E.length - 1)) hp ∉ S := by
      intro hp h
      have hmem : pos (pv w (3 * (E.length - 1)) hp) / 3 ∈ Finset.range (E.length - 1) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (memP h)
      simp only [pos, Finset.mem_range] at hmem
      omega
    have noCopy : ∀ (d j : ℕ) (hj : j + d = E.length - 1), pv w (3 * j) (by omega) ∉ S := by
      intro d
      induction d with
      | zero =>
        intro j hj
        obtain rfl : j = E.length - 1 := by omega
        exact last
      | succ d ih =>
        intro j hj h
        rcases hS (pv w (3 * j + 2) (by omega)) with h2 | ⟨u, hu, hadj⟩
        · have := uniq h h2 (by omega)
          omega
        · rcases copy_nbr hadj.symm with ⟨h', rfl⟩ | ⟨h', rfl, -⟩ | ⟨k, t, ht, rfl, hk, -⟩
          · rw [pv_eq (q := 3 * (j + 1)) (hq := by omega) (by ring)] at hu
            exact ih (j + 1) (by omega) hu
          · have := uniq h hu (by omega)
            omega
          · omega
    refine ⟨fun j hj => noCopy (E.length - 1 - j) j (by omega), ?_⟩
    by_contra hno
    simp only [not_exists, not_and] at hno
    have inner : ∀ i (hi : i + 1 < E.length), pv w (3 * i + 1) (by omega) ∈ S := by
      intro i
      induction i with
      | zero =>
        intro hi
        rcases hS (pv w (3 * 0) (by omega)) with h | ⟨u, hu, hadj⟩
        · exact absurd h (noCopy (E.length - 1) 0 (by omega))
        · rcases copy_nbr hadj.symm with ⟨h', rfl⟩ | ⟨h', rfl, h1⟩ | ⟨k, t, ht, rfl, hk, hs⟩
          · exact hu
          · omega
          · exact absurd hs (hno k t ht hu)
      | succ i ih =>
        intro hi
        rcases hS (pv w (3 * (i + 1)) (by omega)) with h | ⟨u, hu, hadj⟩
        · exact absurd h (noCopy (E.length - 1 - (i + 1)) (i + 1) (by omega))
        · rcases copy_nbr hadj.symm with ⟨h', rfl⟩ | ⟨h', rfl, h1⟩ | ⟨k, t, ht, rfl, hk, hs⟩
          · exact hu
          · have := uniq hu (ih (by omega)) (by omega)
            omega
          · exact absurd hs (hno k t ht hu)
    rcases hS (pv w (3 * (E.length - 1)) (by omega)) with h | ⟨u, hu, hadj⟩
    · exact last h
    · rcases copy_nbr hadj.symm with ⟨h', rfl⟩ | ⟨h', rfl, h1⟩ | ⟨k, t, ht, rfl, hk, hs⟩
      · omega
      · have := uniq hu (inner (E.length - 2) (by omega)) (by omega)
        omega
      · exact absurd hs (hno k t ht hu)
  by_cases hv : v ∈ D
  · exact Or.inl hv
  right
  have hCv : ∀ j : Fin E.length, (E.get j).1 = v.val → (C j).card < 2 := by
    intro j hj
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and,
      not_le] at hv
    exact hv.2 j hj
  obtain ⟨-, j, t, ht, hct, hs⟩ := struct v (notD v hv)
  have hej : E.get j ∈ E := List.get_mem E j
  have hlt := (hE _ hej).1
  by_cases h2 : 2 ≤ (C j).card
  · rcases hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact absurd h2 (not_le.mpr (hCv j h1))
    · refine ⟨⟨(E.get j).1, hEn j⟩, ?_, graph_adj.mpr ⟨fun h => ?_, Or.inl ?_⟩⟩
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨j, rfl, h2⟩
      · have := congrArg Fin.val h
        dsimp only at this
        omega
      · rw [← h1]
        exact hej
  · have hC1 : ∀ x ∈ C j, x = cv j t ht := fun x hx =>
      Finset.card_le_one.mp (by omega) x hx _ (Finset.mem_filter.mpr ⟨hct, rfl⟩)
    have memC : ∀ {s : ℕ} {hs : s < 3}, cv j s hs ∈ S → s = t := by
      intro s hs h
      have := hC1 _ (Finset.mem_filter.mpr ⟨h, rfl⟩)
      simpa only [cv, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] using this
    rcases hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · -- The far inner vertex is dominated by the copy of the other end.
      rcases hS (cv j 2 (by omega)) with h | ⟨u, hu, hadj⟩
      · exact absurd (memC h) (by omega)
      · rcases chain_nbr hadj with ⟨s, hs, rfl, hst⟩ | ⟨b, q, hq, rfl, hq3, hb⟩
        · have := memC hu
          omega
        · have hb' : (E.get j).2 = b.val := by omega
          have hbD : b ∈ D := by
            by_contra hbD
            exact (struct b (notD b hbD)).1 j.val j.isLt
              (by rw [pv_eq (q := 3 * j.val) (hq := by omega) hq3] at hu; exact hu)
          refine ⟨b, hbD, graph_adj.mpr ⟨fun h => ?_, Or.inr ?_⟩⟩
          · have := congrArg Fin.val h
            omega
          · rw [← h1, ← hb']
            exact hej
    · rcases hS (cv j 0 (by omega)) with h | ⟨u, hu, hadj⟩
      · exact absurd (memC h) (by omega)
      · rcases chain_nbr hadj with ⟨s, hs, rfl, hst⟩ | ⟨a, q, hq, rfl, hq3, ha⟩
        · have := memC hu
          omega
        · have ha' : (E.get j).1 = a.val := by omega
          have haD : a ∈ D := by
            by_contra haD
            exact (struct a (notD a haD)).1 j.val j.isLt
              (by rw [pv_eq (q := 3 * j.val) (hq := by omega) hq3] at hu; exact hu)
          refine ⟨a, haD, graph_adj.mpr ⟨fun h => ?_, Or.inl ?_⟩⟩
          · have := congrArg Fin.val h
            omega
          · rw [← h1, ← ha']
            exact hej

-- From a dominating set of the instance within its bound, one of the gadget.
private theorem dom_forward (hE : Ordered n E) (hm : 0 < E.length) {K : ℕ}
    (h : DominatingSetFeasible (n, E, K)) :
    ∃ S : Finset (Vtx n E.length), S.card ≤ K + n * (E.length - 1) + E.length ∧
      ∀ w, w ∈ S ∨ ∃ u ∈ S, (gadget n E).Adj u w := by
  classical
  have hL : len E.length = 3 * E.length - 2 := rfl
  obtain ⟨D, hDK, hD⟩ := h
  change Finset (Fin n) at D
  replace hDK : D.card ≤ K := hDK
  have hEn1 : ∀ j : Fin E.length, (E.get j).1 < n := fun j =>
    lt_trans (hE _ (List.get_mem E j)).1 (hE _ (List.get_mem E j)).2
  have hEn2 : ∀ j : Fin E.length, (E.get j).2 < n := fun j => (hE _ (List.get_mem E j)).2
  have hlt : ∀ j : Fin E.length, (E.get j).1 < (E.get j).2 := fun j => (hE _ (List.get_mem E j)).1
  have hJ : ∀ v : Fin n, v ∉ D → ∃ j : Fin E.length, ∃ u ∈ D,
      ((E.get j).1 = u.val ∧ (E.get j).2 = v.val) ∨
        ((E.get j).1 = v.val ∧ (E.get j).2 = u.val) := by
    intro v hv
    obtain ⟨u, hu, hadj⟩ := (hD v).resolve_left hv
    obtain ⟨-, h | h⟩ := graph_adj.mp hadj
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
      exact ⟨⟨i, hi⟩, u, hu, Or.inl (by simp [List.get_eq_getElem, he])⟩
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
      exact ⟨⟨i, hi⟩, u, hu, Or.inr (by simp [List.get_eq_getElem, he])⟩
  have : Nonempty (Fin E.length) := ⟨⟨0, hm⟩⟩
  choose! J hJ' using hJ
  let a : Fin E.length → Fin n := fun j => ⟨(E.get j).1, hEn1 j⟩
  let b : Fin E.length → Fin n := fun j => ⟨(E.get j).2, hEn2 j⟩
  let tj : Fin E.length → ℕ := fun j =>
    if b j ∉ D ∧ J (b j) = j then 2 else if a j ∉ D ∧ J (a j) = j then 0 else 1
  have htj : ∀ j, tj j < 3 := fun j => by simp only [tj]; split_ifs <;> omega
  let S1 := D.biUnion fun v => (Finset.univ : Finset (Fin E.length)).image fun j =>
    pv (m := E.length) v (3 * j.val) (by omega)
  let S2 := Dᶜ.biUnion fun v => (Finset.univ : Finset (Fin (E.length - 1))).image fun i =>
    pv (m := E.length) v (if i.val < (J v).val then 3 * i.val + 1 else 3 * i.val + 2)
      (by split_ifs <;> omega)
  let S3 := (Finset.univ : Finset (Fin E.length)).image fun j => cv (n := n) j (tj j) (htj j)
  refine ⟨S1 ∪ S2 ∪ S3, ?_, ?_⟩
  · have c1 : S1.card ≤ D.card * E.length := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun v _ => Finset.card_image_le).trans ?_
      simp
    have c2 : S2.card ≤ Dᶜ.card * (E.length - 1) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun v _ => Finset.card_image_le).trans ?_
      simp
    have c3 : S3.card ≤ E.length := Finset.card_image_le.trans (by simp)
    have hc : (S1 ∪ S2 ∪ S3).card ≤ S1.card + S2.card + S3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S1 S2) _)
    rw [Finset.card_compl, Fintype.card_fin] at c2
    have hDn : D.card ≤ n := by simpa using Finset.card_le_univ D
    have e1 : (n - D.card) * (E.length - 1) = n * (E.length - 1) - D.card * (E.length - 1) :=
      Nat.sub_mul _ _ _
    have e2 : D.card * (E.length - 1) ≤ n * (E.length - 1) := Nat.mul_le_mul_right _ hDn
    have e3 : D.card * E.length = D.card * (E.length - 1) + D.card := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  · have mem1 : ∀ {v : Fin n}, v ∈ D → ∀ (j : ℕ) (hj : j < E.length),
        pv v (3 * j) (by omega) ∈ S1 ∪ S2 ∪ S3 := by
      intro v hv j hj
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨v, hv, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩⟩))
    have mem2a : ∀ {v : Fin n}, v ∉ D → ∀ (i : ℕ) (hi : i + 1 < E.length), i < (J v).val →
        pv v (3 * i + 1) (by omega) ∈ S1 ∪ S2 ∪ S3 := by
      intro v hv i hi hij
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_compl.mpr hv, Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _,
          pv_eq (by simp [hij])⟩⟩))
    have mem2b : ∀ {v : Fin n}, v ∉ D → ∀ (i : ℕ) (hi : i + 1 < E.length), (J v).val ≤ i →
        pv v (3 * i + 2) (by omega) ∈ S1 ∪ S2 ∪ S3 := by
      intro v hv i hi hij
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_compl.mpr hv, Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _,
          pv_eq (by simp [show ¬ i < (J v).val by omega])⟩⟩))
    have mem3 : ∀ j : Fin E.length, cv j (tj j) (htj j) ∈ S1 ∪ S2 ∪ S3 := fun j =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have cv_eq : ∀ {j : Fin E.length} {t s : ℕ} {ht : t < 3} {hs : s < 3}, t = s →
        cv (n := n) j t ht = cv j s hs := by
      intro j t s ht hs h
      subst h
      rfl
    intro w
    rcases w with ⟨v, ⟨p, hp⟩⟩ | ⟨j, ⟨t, ht⟩⟩
    · change pv v p hp ∈ S1 ∪ S2 ∪ S3 ∨ ∃ u ∈ S1 ∪ S2 ∪ S3, (gadget n E).Adj u (pv v p hp)
      by_cases hv : v ∈ D
      · rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
        · left
          have := mem1 hv (p / 3) (by omega)
          rwa [pv_eq (q := p) (hq := hp) (by omega)] at this
        · exact Or.inr ⟨_, mem1 hv ((p - 1) / 3) (by omega), adj_pp (Or.inl (by omega))⟩
        · exact Or.inr ⟨_, mem1 hv ((p + 1) / 3) (by omega), adj_pp (Or.inr (by omega))⟩
      · rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
        · rcases lt_trichotomy (p / 3) (J v).val with hi | hi | hi
          · exact Or.inr ⟨_, mem2a hv (p / 3) (by omega) hi, adj_pp (Or.inr (by omega))⟩
          · right
            obtain ⟨u0, hu0, h1 | h1⟩ := hJ' v hv
            · have hb : b (J v) = v := Fin.ext h1.2
              have hc : b (J v) ∉ D ∧ J (b (J v)) = J v := ⟨by rw [hb]; exact hv, by rw [hb]⟩
              have htj : tj (J v) = 2 := by
                simp only [tj]
                split_ifs
                rfl
              have hu := mem3 (J v)
              rw [cv_eq (s := 2) (hs := by omega) htj] at hu
              exact ⟨_, hu, (adj_pc ⟨by omega, Or.inr ⟨rfl, h1.2⟩⟩).symm⟩
            · have ha : a (J v) = v := Fin.ext h1.1
              have hb : b (J v) = u0 := Fin.ext h1.2
              have hc : ¬ (b (J v) ∉ D ∧ J (b (J v)) = J v) := by
                rw [hb]
                exact fun h => h.1 hu0
              have hc' : a (J v) ∉ D ∧ J (a (J v)) = J v := ⟨by rw [ha]; exact hv, by rw [ha]⟩
              have htj : tj (J v) = 0 := by
                simp only [tj]
                split_ifs
                rfl
              have hu := mem3 (J v)
              rw [cv_eq (s := 0) (hs := by omega) htj] at hu
              exact ⟨_, hu, (adj_pc ⟨by omega, Or.inl ⟨rfl, h1.1⟩⟩).symm⟩
          · exact Or.inr ⟨_, mem2b hv (p / 3 - 1) (by omega) (by omega),
              adj_pp (Or.inl (by omega))⟩
        · by_cases hi : p / 3 < (J v).val
          · left
            have := mem2a hv (p / 3) (by omega) hi
            rwa [pv_eq (q := p) (hq := hp) (by omega)] at this
          · exact Or.inr ⟨_, mem2b hv (p / 3) (by omega) (by omega), adj_pp (Or.inr (by omega))⟩
        · by_cases hi : (J v).val ≤ p / 3
          · left
            have := mem2b hv (p / 3) (by omega) hi
            rwa [pv_eq (q := p) (hq := hp) (by omega)] at this
          · exact Or.inr ⟨_, mem2a hv (p / 3) (by omega) (by omega), adj_pp (Or.inl (by omega))⟩
    · change cv j t ht ∈ S1 ∪ S2 ∪ S3 ∨ ∃ u ∈ S1 ∪ S2 ∪ S3, (gadget n E).Adj u (cv j t ht)
      have hl := hlt j
      by_cases hB : b j ∉ D ∧ J (b j) = j
      · have htj : tj j = 2 := by
          simp only [tj]
          split_ifs
          rfl
        have hu := mem3 j
        rw [cv_eq (s := 2) (hs := by omega) htj] at hu
        have haD : a j ∈ D := by
          obtain ⟨u0, hu0, h1 | h1⟩ := hJ' (b j) hB.1
          · rw [hB.2] at h1
            have : a j = u0 := Fin.ext h1.1
            rw [this]
            exact hu0
          · rw [hB.2] at h1
            simp only [b] at h1
            omega
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
        · exact Or.inr ⟨_, mem1 haD j.val j.isLt, adj_pc ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact Or.inr ⟨_, hu, adj_cc (Or.inr rfl)⟩
        · exact Or.inl hu
      · by_cases hA : a j ∉ D ∧ J (a j) = j
        · have htj : tj j = 0 := by
            simp only [tj]
            split_ifs
            rfl
          have hu := mem3 j
          rw [cv_eq (s := 0) (hs := by omega) htj] at hu
          have hbD : b j ∈ D := by
            obtain ⟨u0, hu0, h1 | h1⟩ := hJ' (a j) hA.1
            · rw [hA.2] at h1
              simp only [a] at h1
              omega
            · rw [hA.2] at h1
              have : b j = u0 := Fin.ext h1.2
              rw [this]
              exact hu0
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
          · exact Or.inl hu
          · exact Or.inr ⟨_, hu, adj_cc (Or.inl rfl)⟩
          · exact Or.inr ⟨_, mem1 hbD j.val j.isLt, adj_pc ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
        · have htj : tj j = 1 := by
            simp only [tj]
            split_ifs
            rfl
          have hu := mem3 j
          rw [cv_eq (s := 1) (hs := by omega) htj] at hu
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr ⟨_, hu, adj_cc (Or.inr rfl)⟩
          · exact Or.inl hu
          · exact Or.inr ⟨_, hu, adj_cc (Or.inl rfl)⟩

end Dom

/-! ### Main lemmas (to be proved) -/

/-! ### Well-formedness of the built instance -/

section Formed

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem fwd_lt {x y : Vtx n E.length} (h : Fwd n E x y) :
    num n E.length x < num n E.length y := by
  rcases x with ⟨v, p⟩ | ⟨j, t⟩ <;> rcases y with ⟨w, q⟩ | ⟨k, s⟩ <;> simp only [Fwd] at h <;>
    simp only [num]
  · obtain ⟨rfl, h⟩ := h
    omega
  · have := coord_lt p.isLt v.isLt
    omega
  · omega

private theorem edge_cases (hE : Ordered n E) {e : ℕ × ℕ}
    (he : e ∈ pathEdges n E.length ++ chainEdges n E.length E) :
    ∃ x y, e = (num n E.length x, num n E.length y) ∧ Fwd n E x y := by
  have hL : len E.length = 3 * E.length - 2 := rfl
  obtain ⟨a, b⟩ := e
  rcases List.mem_append.mp he with he | he
  · obtain ⟨v, hv, p, hp, rfl, rfl⟩ := mem_pathEdges.mp he
    refine ⟨.inl (⟨v, hv⟩, ⟨p, by omega⟩), .inl (⟨v, hv⟩, ⟨p + 1, hp⟩), ?_, rfl, rfl⟩
    simp only [num, Prod.mk.injEq, true_and]
    omega
  · obtain ⟨j, hj, h | h | h | h⟩ := mem_chainEdges.mp he <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨.inl (⟨(E[j]).1, lt_trans (hE _ (List.getElem_mem hj)).1
          (hE _ (List.getElem_mem hj)).2⟩, ⟨3 * j, by omega⟩), .inr (⟨j, hj⟩, ⟨0, by omega⟩),
        by simp only [num], rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inr (⟨j, hj⟩, ⟨0, by omega⟩), .inr (⟨j, hj⟩, ⟨1, by omega⟩), rfl, rfl, rfl⟩
    · exact ⟨.inr (⟨j, hj⟩, ⟨1, by omega⟩), .inr (⟨j, hj⟩, ⟨2, by omega⟩), rfl, rfl, rfl⟩
    · exact ⟨.inl (⟨(E[j]).2, (hE _ (List.getElem_mem hj)).2⟩, ⟨3 * j, by omega⟩),
        .inr (⟨j, hj⟩, ⟨2, by omega⟩), by simp only [num], rfl,
        Or.inr ⟨rfl, rfl⟩⟩

private theorem nodup_edges (hE : Ordered n E) :
    (pathEdges n E.length ++ chainEdges n E.length E).Nodup := by
  have hL : len E.length = 3 * E.length - 2 := rfl
  have hz : E.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_zipIdx]
    omega
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [pathEdges, List.nodup_flatMap]
    refine ⟨fun v _ => List.nodup_range.map fun p q h => by simp only [Prod.mk.injEq] at h; omega,
      List.pairwise_lt_range.imp fun {v w} hvw => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    rintro _ ⟨p, hp, rfl⟩ q hq h
    simp only [Prod.mk.injEq] at h
    have := (coord_inj (L := len E.length) (v := v) (w := w) (by omega) (by omega)
      (by omega : p + len E.length * v = q + len E.length * w)).1
    omega
  · rw [chainEdges, List.nodup_flatMap]
    refine ⟨fun q hq => ?_, hz.imp fun {a b} hab => ?_⟩
    · have hj := (List.mem_zipIdx_iff_getElem?.mp hq)
      obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hj
      have h1 := coord_lt (L := len E.length) (show 3 * q.2 < len E.length by omega)
        (lt_trans (hE _ (List.getElem_mem hj)).1 (hE _ (List.getElem_mem hj)).2)
      have h2 := coord_lt (L := len E.length) (show 3 * q.2 < len E.length by omega)
        (hE _ (List.getElem_mem hj)).2
      rw [he] at h1 h2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Prod.mk.injEq, List.nodup_nil, and_true]
      repeat' apply And.intro
      all_goals first | omega | exact not_false
    · rw [Function.onFun, List.disjoint_left]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;>
        omega
  · rintro ⟨s, t⟩ hpe ⟨s', t'⟩ hc h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, hv, p, hp, rfl, rfl⟩ := mem_pathEdges.mp hpe
    have := coord_lt (L := len E.length) (show p + 1 < len E.length from hp) hv
    obtain ⟨j, hj, h | h | h | h⟩ := mem_chainEdges.mp hc <;> omega

end Formed

private theorem build_wellFormed {n K : ℕ} {E : List (ℕ × ℕ)} (hE : Ordered n E)
    (hm : 0 < E.length) (hK : 0 < K) (hKn : K ≤ n) : WellFormed (build (n, E, K)) := by
  refine ⟨⟨nodup_edges hE, fun e he => ?_⟩, by simp only [build]; omega, ?_, fun k hk3 hk8 => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨x, y, rfl, hxy⟩ := edge_cases hE he
    have hlt := fwd_lt hxy
    refine ⟨?_, ?_, hlt.ne, fun hr => ?_⟩
    · change num n E.length x < n * len E.length + E.length * 3
      rw [← toFin_val]
      exact (toFin n E.length x).isLt
    · change num n E.length y < n * len E.length + E.length * 3
      rw [← toFin_val]
      exact (toFin n E.length y).isLt
    · obtain ⟨x', y', h, hxy'⟩ := edge_cases hE hr
      simp only [Prod.mk.injEq] at h
      have := fwd_lt hxy'
      omega
  · obtain ⟨m, hm'⟩ : ∃ m', E.length = m' + 1 := ⟨E.length - 1, by omega⟩
    simp only [build, len, hm']
    have : K + n * m ≤ n * (3 * (m + 1) - 2) := by
      rw [show 3 * (m + 1) - 2 = (m + 1) + 2 * m by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      nlinarith
    simp only [Nat.add_sub_cancel]
    omega
  · rintro ⟨f⟩
    exact gadget_not_cycle hE hk3 hk8 ⟨f.trans (buildIso (K := K) hE).symm.toEmbedding⟩
  · rintro ⟨f⟩
    exact gadget_not_H hE ⟨f.trans (buildIso (K := K) hE).symm.toEmbedding⟩
  · rintro ⟨f⟩
    exact gadget_not_X85 hE ⟨f.trans (buildIso (K := K) hE).symm.toEmbedding⟩
  · rintro ⟨f⟩
    exact gadget_not_k14 hE ⟨f.trans (buildIso (K := K) hE).symm.toEmbedding⟩

private theorem build_feasible_iff {n K : ℕ} {E : List (ℕ × ℕ)} (hE : Ordered n E)
    (hm : 0 < E.length) :
    DominatingSetFeasible (build (n, E, K)) ↔ DominatingSetFeasible (n, E, K) := by
  constructor
  · rintro ⟨S, hS, hdom⟩
    refine dom_reverse hE hm (S.map (toFin n E.length).symm.toEmbedding) (fun w => ?_) ?_
    · rcases hdom (toFin n E.length w) with h | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_map.mpr ⟨_, h, by simp⟩)
      · obtain ⟨x, rfl⟩ := (toFin n E.length).surjective u
        exact Or.inr ⟨x, Finset.mem_map.mpr ⟨_, hu, Equiv.symm_apply_apply _ x⟩,
          (build_adj hE x w).mp hadj⟩
    · exact (Finset.card_map _).trans_le hS
  · intro h
    obtain ⟨S, hS, hdom⟩ := dom_forward hE hm h
    refine ⟨S.map (toFin n E.length).toEmbedding, (Finset.card_map _).trans_le hS, fun x => ?_⟩
    obtain ⟨w, rfl⟩ := (toFin n E.length).surjective x
    rcases hdom w with h | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_map_of_mem _ h)
    · exact Or.inr ⟨toFin n E.length u, Finset.mem_map_of_mem _ hu, (build_adj hE u w).mpr hadj⟩

/-! ### The incidence instance of VERTEX COVER -/

section Incidence

open DominatingSet (incidenceInstance incidenceLinks)

private theorem links_eq (c : ℕ) (es : List (ℕ × ℕ)) :
    incidenceLinks c es =
      es.zipIdx.flatMap fun q => [(q.1.1 + 2, c + q.2), (q.1.2 + 2, c + q.2)] := by
  suffices h : ∀ s, incidenceLinks (c + s) es =
      (es.zipIdx s).flatMap fun q => [(q.1.1 + 2, c + q.2), (q.1.2 + 2, c + q.2)] by
    simpa using h 0
  induction es with
  | nil => intro s; rfl
  | cons e es ih =>
    intro s
    rw [incidenceLinks, List.zipIdx_cons, List.flatMap_cons, show c + s + 1 = c + (s + 1) by ring,
      ih (s + 1)]
    rfl

-- Both ends of every pair are below the vertex count, the first below the second.
private theorem incidence_ordered {n k : ℕ} {es : List (ℕ × ℕ)} (hes : Ordered n es) :
    Ordered (incidenceInstance n k es).1 (incidenceInstance n k es).2.1 := by
  intro e he
  rcases List.mem_append.mp he with hs | hl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_range] at hj
    simp only [incidenceInstance]
    omega
  · rw [links_eq] at hl
    obtain ⟨⟨f, i⟩, hq, hf⟩ := List.mem_flatMap.mp hl
    obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at hi hfe
    have := hes f (hfe ▸ List.getElem_mem hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    simp only [incidenceInstance]
    rcases hf with rfl | rfl <;> dsimp only <;> omega

-- An edge list whose pairs are increasing and below the vertex count, with no repeated pair.
private theorem wellFormed_of_ordered {N K : ℕ} {es : List (ℕ × ℕ)} (hes : Ordered N es)
    (hnd : es.Nodup) : DominatingSet.WellFormed (N, es, K) :=
  ⟨hnd, fun e he => ⟨lt_trans (hes e he).1 (hes e he).2, (hes e he).2, (hes e he).1.ne,
    fun h => absurd (hes _ h).1 (Nat.lt_asymm (hes e he).1)⟩⟩

private theorem incidence_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)} (hes : Ordered n es) :
    DominatingSet.WellFormed (incidenceInstance n k es) := by
  refine wellFormed_of_ordered (incidence_ordered (k := k) hes) ?_
  have first : ∀ e ∈ incidenceLinks (n + 2) es, 2 ≤ e.1 := by
    intro e he
    rw [links_eq] at he
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp
  refine List.nodup_append.mpr ⟨List.nodup_range.map fun i j h => by simpa using h, ?_,
    fun x hx y hy hxy => ?_⟩
  · rw [links_eq, List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
      have := hes _ (List.getElem_mem hi)
      rw [he] at this
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton, Prod.mk.injEq, not_and]
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [Function.onFun, List.disjoint_left]
      simp only [List.getElem_zipIdx, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) (h | h) <;> simp only [Prod.mk.injEq] at h <;> omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    have := first y hy
    rw [← hxy] at this
    simp at this

end Incidence

/-! ### The reduction from VERTEX COVER -/

-- The tuple that the CLIQUE converter writes, and the input string.
private abbrev Fields := ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def invalid : DominatingSetInstance := (0, [], 0)

-- The input string bounds the number of vertices, which the converter writes in binary.
private def cap (a : Fields × List Bool) : ℕ := if a.1.1 < a.2.length then a.1.1 else a.2.length

private def transform (a : Fields × List Bool) : DominatingSetInstance :=
  if cap a < a.1.2.2.1 then invalid
  else build (DominatingSet.incidenceInstance (cap a) a.1.2.2.1 a.1.2.1)

private theorem dec_encode (i : DominatingSetInstance) :
    dominatingSetGirthNineHX85K14FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetGirthNineHX85K14FreeDec]

private theorem length_links (c : ℕ) (es : List (ℕ × ℕ)) :
    (DominatingSet.incidenceLinks c es).length = 2 * es.length := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [DominatingSet.incidenceLinks, List.length_cons, List.length_cons, ih]
    simp only [List.length_cons]
    ring

private theorem poly_transform : PolyRaw transform := by
  have hL : ∀ m, len m = 3 * m - 2 := fun _ => rfl
  -- Sizes against the length of the encoded input.
  have h2 : ∀ a : Fields × List Bool, a.2.length ≤ (bitEncode a).length := by
    intro a
    rw [PolyRaw.encode_prod, List.length_append, FrameLoop.length_bitEncode_bits]
    omega
  have h1 : ∀ a : Fields × List Bool, a.1.2.1.length ≤ (bitEncode a).length := by
    intro a
    have := PolyRaw.length_le_encode_list a.1.2.1
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod, PolyRaw.encode_prod]
    simp only [List.length_append, length_delimit]
    omega
  have hcapw : ∀ a, cap a ≤ a.2.length := fun a => by simp only [cap]; split_ifs <;> omega
  have hfst : ∀ q : (Fields × List Bool) × ℕ, (bitEncode q.1).length ≤ (bitEncode q).length := by
    intro q
    rw [PolyRaw.encode_prod q, List.length_append, length_delimit]
    omega
  -- The pieces of the input.
  have hes : PolyRaw fun a : Fields × List Bool => a.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw fun a : Fields × List Bool => a.1.2.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hcap : PolyRaw cap := by
    have hn : PolyRaw fun a : Fields × List Bool => a.1.1 := PolyRaw.fst.comp PolyRaw.fst
    have hw : PolyRaw fun a : Fields × List Bool => a.2.length := PolyRaw.snd.comp PolyRaw.length
    exact (PolyRaw.ite ((hn.pair hw).comp PolyRaw.natLt) hn hw).congr fun a => by
      simp only [cap, decide_eq_true_eq]
  -- The incidence instance.
  let inc : Fields × List Bool → DominatingSetInstance := fun a =>
    DominatingSet.incidenceInstance (cap a) a.1.2.2.1 a.1.2.1
  have hspokes : PolyRaw fun a : Fields × List Bool =>
      (List.range (cap a + 1)).map fun j => ((0 : ℕ), j + 1) := by
    refine PolyRaw.listMap (h := fun a => List.range (cap a + 1))
      (PolyRaw.range (hcap.comp PolyRaw.succ) (Polynomial.X + 1) fun a => ?_)
      ((PolyRaw.const 0).pair (PolyRaw.snd.comp PolyRaw.succ))
    have := hcapw a
    have := h2 a
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hlinks : PolyRaw fun a : Fields × List Bool =>
      DominatingSet.incidenceLinks (cap a + 2) a.1.2.1 := by
    have hc2 : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) => cap r.1 + 2 + r.2.2 :=
      ((PolyRaw.fst.comp hcap).natAdd (PolyRaw.const 2)).natAdd (PolyRaw.snd.comp PolyRaw.snd)
    have hx1 : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) => r.2.1.1 + 2 :=
      (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)).natAdd (PolyRaw.const 2)
    have hx2 : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) => r.2.1.2 + 2 :=
      (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)).natAdd (PolyRaw.const 2)
    exact (PolyRaw.listFlatMap (h := fun a : Fields × List Bool => a.1.2.1.zipIdx)
      (f := fun a q => [(q.1.1 + 2, cap a + 2 + q.2), (q.1.2 + 2, cap a + 2 + q.2)])
      (hes.comp PolyRaw.zipIdx) ((hx1.pair hc2).cons (hx2.pair hc2).singleton)).congr
        fun a => (links_eq _ _).symm
  have hE : PolyRaw fun a => (inc a).2.1 := hspokes.append hlinks
  have hN : PolyRaw fun a => (inc a).1 :=
    (hcap.natAdd (PolyRaw.const 2)).natAdd (hes.comp PolyRaw.length)
  have hK : PolyRaw fun a => (inc a).2.2 := hk.comp PolyRaw.succ
  have hm : PolyRaw fun a => (inc a).2.1.length := hE.comp PolyRaw.length
  have hLm : PolyRaw fun a => len (inc a).2.1.length :=
    ((PolyRaw.const 3).natMul hm).natSub (PolyRaw.const 2)
  have hmb : ∀ a, (inc a).2.1.length = cap a + 1 + 2 * a.1.2.1.length := by
    intro a
    simp only [inc, DominatingSet.incidenceInstance, List.length_append, List.length_map,
      List.length_range, length_links]
  have hpath : PolyRaw fun a => pathEdges (inc a).1 (inc a).2.1.length := by
    refine PolyRaw.listFlatMap (h := fun a => List.range (inc a).1)
      (PolyRaw.range hN (Polynomial.C 2 * Polynomial.X + 2) fun a => ?_) ?_
    · have := hcapw a
      have := h2 a
      have := h1 a
      simp only [inc, DominatingSet.incidenceInstance, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    refine PolyRaw.listMap (h := fun q : (Fields × List Bool) × ℕ =>
      List.range (len (inc q.1).2.1.length - 1))
      (PolyRaw.range ((PolyRaw.fst.comp hLm).natSub (PolyRaw.const 1))
        (Polynomial.C 9 * Polynomial.X + 9) fun q => ?_) ?_
    · have := hcapw q.1
      have := h2 q.1
      have := h1 q.1
      have := hfst q
      have := hmb q.1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat, hL]
      omega
    · have hs : PolyRaw fun r : ((Fields × List Bool) × ℕ) × ℕ =>
          len (inc r.1.1).2.1.length * r.1.2 + r.2 :=
        (((PolyRaw.fst.comp PolyRaw.fst).comp hLm).natMul
          (PolyRaw.fst.comp PolyRaw.snd)).natAdd PolyRaw.snd
      exact hs.pair (hs.comp PolyRaw.succ)
  have hchain : PolyRaw fun a => chainEdges (inc a).1 (inc a).2.1.length (inc a).2.1 := by
    refine PolyRaw.listFlatMap (h := fun a => (inc a).2.1.zipIdx) (hE.comp PolyRaw.zipIdx) ?_
    have hj : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) => 3 * r.2.2 :=
      (PolyRaw.const 3).natMul (PolyRaw.snd.comp PolyRaw.snd)
    have hLr : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) =>
        len (inc r.1).2.1.length := PolyRaw.fst.comp hLm
    have hc : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) =>
        (inc r.1).1 * len (inc r.1).2.1.length + 3 * r.2.2 :=
      ((PolyRaw.fst.comp hN).natMul hLr).natAdd hj
    have hc1 := hc.comp PolyRaw.succ
    have hc2 := hc1.comp PolyRaw.succ
    have he1 : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) =>
        len (inc r.1).2.1.length * r.2.1.1 + 3 * r.2.2 :=
      (hLr.natMul (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))).natAdd hj
    have he2 : PolyRaw fun r : (Fields × List Bool) × ((ℕ × ℕ) × ℕ) =>
        len (inc r.1).2.1.length * r.2.1.2 + 3 * r.2.2 :=
      (hLr.natMul (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd))).natAdd hj
    exact (he1.pair hc).cons ((hc.pair hc1).cons ((hc1.pair hc2).cons (he2.pair hc2).singleton))
  have hbuild : PolyRaw fun a => build (inc a) :=
    ((hN.natMul hLm).natAdd (hm.natMul (PolyRaw.const 3))).pair ((hpath.append hchain).pair
      ((hK.natAdd (hN.natMul (hm.natSub (PolyRaw.const 1)))).natAdd hm))
  exact (PolyRaw.ite ((hcap.pair hk).comp PolyRaw.natLt) (PolyRaw.const invalid) hbuild).congr
    fun a => by simp only [transform, decide_eq_true_eq, inc]

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect in
private theorem vc_reduces :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec dominatingSetGirthNineHX85K14FreeDec := by
  obtain ⟨G, hG, hGe⟩ := poly_transform
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then [] else
      G (delimit (cliqueToDensest x) ++ bitEncode x), ?_, fun x => ?_⟩
  · open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction in
    exact FrameLoop.polyIte (isPolyTime_cliqueToDensest.comp FrameLoop.polyIsEmpty)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
      ((FrameLoop.polyPack isPolyTime_cliqueToDensest
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode).comp hG)
  have hno : dominatingSetGirthNineHX85K14FreeDec [] = false := rfl
  dsimp only
  cases hx : decodeKG x with
  | none =>
    rw [show cliqueToDensest x = [] by rw [cliqueToDensest, hx]]
    simp only [List.isEmpty_nil, ite_true, hno]
    exact kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hxe := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · have hc : cliqueToDensest x = bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        rw [cliqueToDensest, hx]
        simp only [hb, ↓reduceIte]
      have hne : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
        rw [PolyRaw.encode_prod]
        cases bitEncode n <;> rfl
      rw [hc, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show delimit (bitEncode (n, edgesOfBits n bits, k, k.choose 2)) ++ bitEncode x =
        bitEncode ((n, edgesOfBits n bits, k, k.choose 2), x) from rfl, hGe]
      have hnx : cap ((n, edgesOfBits n bits, k, k.choose 2), x) = n := by
        have : n ≤ x.length := by
          rw [hxe]
          simp [encodeKG]
          omega
        simp only [cap]
        split_ifs <;> omega
      have hes : Ordered n (edgesOfBits n bits) := fun e he => edge_increasing he
      simp only [transform, hnx]
      rw [Bool.eq_iff_iff]
      rw [hxe, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
      by_cases hk : n < k
      · simp only [hk, ↓reduceIte, dec_encode, invalid, WellFormed]
        constructor
        · rintro ⟨s, hs, -⟩
          have := s.card_le_univ
          simp only [Fintype.card_fin] at this
          omega
        · rintro ⟨⟨-, h, -⟩, -⟩
          omega
      · simp only [hk, ↓reduceIte, dec_encode]
        have hinc := incidence_ordered (k := k) hes
        have hm : 0 < (DominatingSet.incidenceInstance n k (edgesOfBits n bits)).2.1.length := by
          simp [DominatingSet.incidenceInstance]
        rw [← DominatingSet.incidenceInstance_iff hb (by omega),
          and_iff_right (incidence_wellFormed hes)]
        have hwf : WellFormed (build (DominatingSet.incidenceInstance n k (edgesOfBits n bits))) :=
          build_wellFormed (K := k + 1) hinc hm (by omega)
            (by omega)
        rw [and_iff_right hwf]
        exact (build_feasible_iff (K := k + 1) hinc hm).symm
    · rw [show cliqueToDensest x = [] by rw [cliqueToDensest, hx]; simp only [hb, ↓reduceIte]]
      simp only [List.isEmpty_nil, ite_true, hno]
      rw [hxe, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩
K_1,4-free graphs.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: per ISGCI, class gc_529 ((C4,C5,C6,C7,C8,H,X85,triangle)-free
∩ K1,4-free), Domination is NP-complete (ISGCI class reference: Zverovich and Zverovich (2006)). -/
public theorem satDec_polyManyOneRed_dominatingSetGirthNineHX85K14Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetGirthNineHX85K14FreeDec :=
  (Cslib.Complexity.Karp.vertexCoverDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans vc_reduces

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
