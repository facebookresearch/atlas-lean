/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.ProdSigma

/-!
# SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS

This module proves `satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphs`: SAT has a
polynomial-time many-one reduction to `partitionIntoHamiltonianSubgraphsDec`. The reduction is
derived here, from the library's reduction of SAT to 3-COLOR. The works cited below for the
NP-hardness result are listed in full in
`CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

open BitstringEncoding ComplexityTheory Function
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Edge := ℕ × ℕ

variable {m n : ℕ}

/-! ## Colorings as cycle covers of a layered digraph -/

-- The nodes are the cells `(e, x, k)`, for a layer `e`, a vertex `x` and a color `k`, and one hub
-- for each vertex.
private abbrev Node (m n : ℕ) := (Fin (m + 3) × Fin n × Fin 3) ⊕ Fin n

-- `Arc T u v` says that there is an arc `u → v`. The map `T e` permutes the pairs `(x, k)`. Two
-- arcs enter the cell `p` of the layer `e`. One starts at the cell `T e p` of the previous layer,
-- cyclically. The other starts at the cell `T e p` of the layer `e` itself, or at the hub of its
-- vertex if `e = 0`. The arcs into a hub start at the three cells of its vertex in layer 0.
private def Arc (T : Fin (m + 3) → Fin n × Fin 3 → Fin n × Fin 3) (u : Node m n) :
    Node m n → Prop
  | .inl (e, p) => u = .inl (e - 1, T e p) ∨ u = if e = 0 then .inr (T e p).1 else .inl (e, T e p)
  | .inr x => ∃ k, u = .inl (0, x, k)

section Cover

variable {T : Fin (m + 3) → Fin n × Fin 3 → Fin n × Fin 3}

private theorem sub_one_ne (e : Fin (m + 3)) : e - 1 ≠ e := by
  simp [sub_eq_self]

private theorem sub_two_ne (e : Fin (m + 3)) : e - 1 - 1 ≠ e := by
  rw [sub_sub, ne_eq, sub_eq_self, Fin.ext_iff]
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

-- A coloring `c` gives a cover, described by the predecessor `g v` of each node `v`. The cell `p`
-- of the layer `e` is entered from the previous layer unless `T e p` has the color of its vertex.
private theorem exists_cover (hT : ∀ e, Injective (T e)) {c : Fin n → Fin 3}
    (hc : ∀ e p, c p.1 = p.2 → c (T e p).1 ≠ (T e p).2) :
    ∃ g : Node m n → Node m n, Injective g ∧ ∀ v, Arc T (g v) v ∧ g v ≠ v ∧ g (g v) ≠ v := by
  let g : Node m n → Node m n
    | .inl (e, p) => if c (T e p).1 = (T e p).2 then
        (if e = 0 then .inr (T e p).1 else .inl (e, T e p)) else .inl (e - 1, T e p)
    | .inr x => .inl (0, x, c x)
  have h₁ := sub_one_ne (m := m)
  have h₂ := sub_two_ne (m := m)
  refine ⟨g, ?_, ?_⟩
  · have h₃ (e e' : Fin (m + 3)) (h : e - 1 = e' - 1) : e = e' := sub_left_injective h
    rintro (⟨e, p⟩ | x) (⟨e', p'⟩ | x') h
    · have := @hT e p p'
      grind
    all_goals grind
  · rintro (⟨e, p⟩ | x)
    · have := hc e p
      have := hc e (T e p)
      refine ⟨by simp only [Arc]; grind, by grind, by grind⟩
    · exact ⟨⟨_, rfl⟩, by grind, by grind⟩

-- Conversely, a cover enters the hub of `x` from a cell `(0, x, k)`. By induction, it leaves the
-- cell `(e, x, k)` of any other layer `e` by the arc that stays in this layer.
private theorem exists_color (hT : ∀ e, Injective (T e)) {g : Node m n → Node m n}
    (hg : Injective g) (h : ∀ v, Arc T (g v) v ∧ g (g v) ≠ v) :
    ∃ c : Fin n → Fin 3, ∀ e ≠ 0, ∀ p, T e (T e p) = p → c p.1 = p.2 →
      c (T e p).1 ≠ (T e p).2 := by
  choose c hc using fun x => (h (.inr x)).1
  have key (e : Fin (m + 3)) : e ≠ 0 → ∀ p, c (T e p).1 = (T e p).2 →
      g (.inl (e, p)) = .inl (e, T e p) := by
    induction e using Fin.induction with
    | zero => exact fun h => (h rfl).elim
    | succ e ih =>
      intro he p hp
      have hs : e.succ - 1 = e.castSucc := by rw [← Fin.coeSucc_eq_succ, add_sub_cancel_right]
      have hf := (h (.inl (e.succ, p))).1
      simp only [Arc, hs, he, ite_false] at hf
      obtain ⟨q, hq⟩ := Finite.surjective_of_injective (hT e.castSucc) (T e.succ p)
      have hne := (Fin.castSucc_lt_succ (i := e)).ne
      have hx := hc (T e.succ p).1
      have hinj := @hg (.inl (e.succ, p))
      grind
  refine ⟨c, fun e he p hpp hp hq => (h (.inl (e, p))).2 ?_⟩
  rw [key e he p hq, key e he (T e p) (by rw [hpp]; exact hp), hpp]

end Cover

/-! ## The digraph of an edge list -/

variable {es : List Edge} {d p p' : Edge}

-- In the layer of an edge `d`, the map `T e` exchanges the ends of `d` and keeps the color. It
-- moves the other vertices to their next color.
private def turn (d p : Edge) : Edge :=
  if p.1 = d.1 then (d.2, p.2) else if p.1 = d.2 then (d.1, p.2) else (p.1, (p.2 + 1) % 3)

-- The first three layers belong to no edge, and each edge has a layer of its own after them. With
-- three layers or more, going back one or two layers always leads to a different layer.
private def layers (n : ℕ) (es : List Edge) : List Edge := (n, n) :: (n, n) :: (n, n) :: es

-- The numbers of the cell `(e, x, k)`, where `p = (x, k)`, and of the hub of `x`.
private def cell (n e : ℕ) (p : Edge) : ℕ := p.2 + 3 * p.1 + n * 3 * e
private def hub (n m x : ℕ) : ℕ := (m + 3) * (n * 3) + x

-- The arcs into the cell `p` of the layer `e`, which belongs to `d`.
private def into (n m : ℕ) (d : Edge) (e : ℕ) (p : Edge) : List Edge :=
  [(cell n (if e = 0 then m + 2 else e - 1) (turn d p), cell n e p),
    (if e = 0 then hub n m (turn d p).1 else cell n e (turn d p), cell n e p)]

-- The arcs into all cells, followed by the arcs into the hubs.
private def arcs (n : ℕ) (es : List Edge) : List Edge :=
  ((layers n es).zipIdx ×ˢ List.range n ×ˢ List.range 3).flatMap
      (fun t => into n es.length t.1.1 t.1.2 t.2) ++
    (List.range n ×ˢ List.range 3).map fun p => (cell n 0 p, hub n es.length p.1)

private def digraph (n : ℕ) (es : List Edge) : PartitionIntoHamiltonianSubgraphsInstance :=
  ((es.length + 3) * (n * 3) + n, arcs n es)

private def number (n : ℕ) (es : List Edge) : Node es.length n ≃ Fin (digraph n es).1 :=
  ((((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv).sumCongr (.refl _)).trans
    finSumFinEquiv

private theorem number_cell (e : Fin (es.length + 3)) (p : Fin n × Fin 3) :
    (number n es (.inl (e, p))).val = cell n e (p.1, p.2) := rfl

private theorem number_hub (x : Fin n) : (number n es (.inr x)).val = hub n es.length x := rfl

private theorem cell_inj {e e' : ℕ} (hp : p.1 < n ∧ p.2 < 3) (hp' : p'.1 < n ∧ p'.2 < 3)
    (h : cell n e p = cell n e' p') : e = e' ∧ p = p' := by
  unfold cell at h
  have h₁ := congrArg (· % (n * 3)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show p.2 + 3 * p.1 < n * 3 by omega),
    Nat.mod_eq_of_lt (show p'.2 + 3 * p'.1 < n * 3 by omega)] at h₁
  exact ⟨Nat.eq_of_mul_eq_mul_left (show 0 < n * 3 by omega) (by omega),
    Prod.ext (by omega) (by omega)⟩

private theorem cell_lt_hub {e x : ℕ} (he : e < m + 3) (hp : p.1 < n ∧ p.2 < 3) :
    cell n e p < hub n m x := by
  have := Nat.mul_le_mul_left (n * 3) (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ, Nat.mul_comm (n * 3) (m + 3)] at this
  unfold cell hub
  omega

-- The pairs that may appear in `layers n es` for a loopless graph on `n` vertices.
private def Good (n : ℕ) (d : Edge) : Prop := d = (n, n) ∨ d.1 < n ∧ d.2 < n ∧ d.1 ≠ d.2

private theorem good_layers (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ d ∈ layers n es, Good n d := by
  simpa [layers, Good] using fun a b h => .inr (hb _ h)

private theorem turn_lt (hd : Good n d) (hp : p.1 < n ∧ p.2 < 3) :
    (turn d p).1 < n ∧ (turn d p).2 < 3 := by
  unfold turn Good at *
  grind

private theorem turn_ne (hd : Good n d) (hx : p.1 < n) : turn d p ≠ p := by
  unfold turn Good at *
  grind

private theorem turn_inj (hk : p.2 < 3) (hk' : p'.2 < 3) (h : turn d p = turn d p') : p = p' := by
  unfold turn at h
  grind

private theorem turn_color {c : ℕ → Fin 3} (hd : d = (n, n) ∨ c d.1 ≠ c d.2) (hx : p.1 < n)
    (h : (c p.1).val = p.2) : (c (turn d p).1).val ≠ (turn d p).2 := by
  unfold turn
  grind

private theorem exists_layer (n : ℕ) (e : Fin (es.length + 3)) :
    ∃ d, (layers n es)[e.val]? = some d :=
  ⟨_, List.getElem?_eq_getElem (l := layers n es) e.isLt⟩

-- The map `T e` acts as `turn` on the layer `e`.
private def Follows (es : List Edge) (T : Fin (es.length + 3) → Fin n × Fin 3 → Fin n × Fin 3) :
    Prop :=
  ∀ (e : Fin (es.length + 3)) p d, (layers n es)[e.val]? = some d →
    turn d (p.1.val, p.2.val) = ((T e p).1.val, (T e p).2.val)

private theorem exists_follows (hg : ∀ d ∈ layers n es, Good n d) :
    ∃ T : Fin (es.length + 3) → Fin n × Fin 3 → Fin n × Fin 3, Follows es T := by
  have key (e : Fin (es.length + 3)) (p : Fin n × Fin 3) : ∃ q : Fin n × Fin 3, ∀ d,
      (layers n es)[e.val]? = some d → turn d (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
    obtain ⟨d, hd⟩ := exists_layer n e
    have h := turn_lt (p := (p.1, p.2)) (hg _ (List.mem_of_getElem? hd)) ⟨p.1.isLt, p.2.isLt⟩
    exact ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), fun d' hd' => by rw [Option.some.inj (hd'.symm.trans hd)]⟩
  choose T hT using key
  exact ⟨T, hT⟩

variable {T : Fin (es.length + 3) → Fin n × Fin 3 → Fin n × Fin 3}

-- `arcs` lists the arcs of `Arc`.
private theorem mem_arcs (hT : Follows es T) {a : Edge} :
    a ∈ arcs n es ↔ ∃ u v, Arc T u v ∧ ((number n es u).val, (number n es v).val) = a := by
  have key (e : Fin (es.length + 3)) (x : Fin n) (k : Fin 3) (d : Edge)
      (hd : (layers n es)[e.val]? = some d) : a ∈ into n es.length d e (x, k) ↔
        ∃ u, Arc T u (.inl (e, x, k)) ∧ ((number n es u).val, cell n e (x, k)) = a := by
    have ht := hT e (x, k) d hd
    simp only at ht
    simp only [into, ht, List.mem_cons, List.not_mem_nil, or_false, Arc, or_and_right, exists_or,
      exists_eq_left, eq_comm (a := a)]
    by_cases h : e = 0 <;> simp [h, number_cell, number_hub, Fin.coe_sub_one]
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_product,
    List.mem_range, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro (⟨d₁, d₂, e, x, k, ⟨hd, hx, hk⟩, h⟩ | ⟨x, k, ⟨hx, hk⟩, rfl⟩)
    · lift e to Fin (es.length + 3) using (List.getElem?_eq_some_iff.1 hd).1
      lift x to Fin n using hx
      lift k to Fin 3 using hk
      obtain ⟨u, hu, rfl⟩ := (key e x k _ hd).1 h
      exact ⟨u, _, hu, rfl⟩
    · exact ⟨.inl (0, ⟨x, hx⟩, ⟨k, hk⟩), .inr ⟨x, hx⟩, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨e, x, k⟩ | x, h, rfl⟩
    · obtain ⟨d, hd⟩ := exists_layer n e
      exact .inl ⟨_, _, e, x, k, ⟨hd, x.isLt, k.isLt⟩, (key e x k _ hd).2 ⟨u, h, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := h
      exact .inr ⟨x, k, ⟨x.isLt, k.isLt⟩, rfl⟩

/-! ### Well-formedness -/

private theorem arcs_nodup (hg : ∀ d ∈ layers n es, Good n d) : (arcs n es).Nodup := by
  have hr : (List.range n ×ˢ List.range 3).Nodup := List.nodup_range.product List.nodup_range
  have hz : (layers n es).zipIdx.Nodup := .of_map Prod.snd (by simp [List.nodup_range'])
  have mem {t : (Edge × ℕ) × Edge} (h : t ∈ (layers n es).zipIdx ×ˢ List.range n ×ˢ List.range 3) :
      (layers n es)[t.1.2]? = some t.1.1 ∧ t.1.2 < es.length + 3 ∧ t.2.1 < n ∧ t.2.2 < 3 := by
    obtain ⟨⟨d, e⟩, x, k⟩ := t
    simp only [List.mem_product, List.mem_zipIdx_iff_getElem?, List.mem_range] at h
    exact ⟨h.1, (List.getElem?_eq_some_iff.1 h.1).1, h.2⟩
  have snd {t : (Edge × ℕ) × Edge} {a : Edge} (h : a ∈ into n es.length t.1.1 t.1.2 t.2) :
      a.2 = cell n t.1.2 t.2 := by
    simp only [into, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun t ht => ?_, ?_⟩, hr.map_on ?_, ?_⟩
  · obtain ⟨hd, he, hp⟩ := mem ht
    have hq := turn_lt (hg _ (List.mem_of_getElem? hd)) hp
    simp only [into, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true, Prod.mk.injEq]
    split <;> intro h
    · exact (cell_lt_hub (by omega) hq).ne h
    · have := (cell_inj hq hq h).1
      omega
  · refine (hz.product hr).pairwise_of_forall_ne fun t ht t' ht' hne a ha ha' => hne ?_
    obtain ⟨hd, -, hp⟩ := mem ht
    obtain ⟨hd', -, hp'⟩ := mem ht'
    obtain ⟨he, hp⟩ := cell_inj hp hp' ((snd ha).symm.trans (snd ha'))
    rw [he, hd', Option.some.injEq] at hd
    exact Prod.ext (Prod.ext hd.symm he) hp
  · rintro ⟨x, k⟩ hp ⟨x', k'⟩ hp' h
    simp only [List.mem_product, List.mem_range] at hp hp'
    exact (cell_inj hp hp' (congrArg Prod.fst h)).2
  · intro a ha b hb hab
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, he, hp⟩ := mem ht
    exact (cell_lt_hub he hp).ne ((snd ha).symm.trans (congrArg Prod.snd hab))

private theorem wellFormed_digraph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (digraph n es) := by
  have hg := good_layers hb
  obtain ⟨T, hT⟩ := exists_follows hg
  refine ⟨arcs_nodup hg, fun a ha => ?_⟩
  obtain ⟨u, v, h, rfl⟩ := (mem_arcs hT).1 ha
  refine ⟨Fin.isLt _, Fin.isLt _, fun huv => ?_⟩
  obtain rfl := (number n es).injective (Fin.ext huv)
  rcases u with ⟨e, p⟩ | x
  · obtain ⟨d, hd⟩ := exists_layer n e
    have ht := turn_ne (p := (p.1, p.2)) (hg _ (List.mem_of_getElem? hd)) p.1.isLt
    have := sub_one_ne e
    simp only [hT e p _ hd, Arc] at ht h
    grind
  · simp [Arc] at h

/-! ### Feasibility -/

-- The map `g` sends each node to its predecessor, so it is the inverse of the permutation.
private theorem feasible_iff {V : Type} [Finite V] {i : PartitionIntoHamiltonianSubgraphsInstance}
    (φ : V ≃ Fin i.1) : PartitionIntoHamiltonianSubgraphsFeasible i ↔ ∃ g : V → V, Injective g ∧
      ∀ v, ((φ (g v)).val, (φ v).val) ∈ i.2 ∧ g v ≠ v ∧ g (g v) ≠ v := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨(φ.trans σ.symm).trans φ.symm, Equiv.injective _, fun v => ?_⟩
    have ha := (h (σ.symm (φ v))).1
    rw [Equiv.apply_symm_apply] at ha
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, ne_eq, Equiv.symm_apply_eq]
    exact ⟨ha, (h (φ v)).2.1.symm, (h (φ v)).2.2.symm⟩
  · rintro ⟨g, hg, h⟩
    let τ := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
    refine ⟨(τ.trans φ).symm.trans φ, fun y => ?_⟩
    obtain ⟨v, rfl⟩ := (τ.trans φ).surjective y
    obtain ⟨w, rfl⟩ := τ.surjective v
    simp only [Graph, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply, ne_eq,
      φ.injective.eq_iff]
    exact ⟨(h (τ w)).1, (h (τ w)).2.1.symm, (h w).2.2.symm⟩

private theorem feasible_digraph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    PartitionIntoHamiltonianSubgraphsFeasible (digraph n es) ↔ ∃ c, ColProper c es := by
  obtain ⟨T, hT⟩ := exists_follows (good_layers hb)
  have inj (e) : Injective (T e) := fun p q h => by
    obtain ⟨d, hd⟩ := exists_layer n e
    have := turn_inj p.2.isLt q.2.isLt ((hT e p _ hd).trans (h ▸ (hT e q _ hd).symm))
    simpa [Prod.ext_iff, Fin.ext_iff] using this
  have hφ (u v : Node es.length n) :
      ((number n es u).val, (number n es v).val) ∈ (digraph n es).2 ↔ Arc T u v := by
    refine (mem_arcs hT).trans ⟨?_, fun h => ⟨u, v, h, rfl⟩⟩
    rintro ⟨u', v', h, he⟩
    simp only [Prod.mk.injEq, Fin.val_inj, (number n es).injective.eq_iff] at he
    rwa [← he.1, ← he.2]
  simp only [feasible_iff (number n es), hφ]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨c, hc⟩ := exists_color inj hg fun v => ⟨(h v).1, (h v).2.2⟩
    refine ⟨fun x => if hx : x < n then c ⟨x, hx⟩ else 0, fun d hd => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hb d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    let e : Fin (es.length + 3) := ⟨j + 3, by omega⟩
    let a : Fin n := ⟨es[j].1, h₁⟩
    let b : Fin n := ⟨es[j].2, h₂⟩
    have ht (p q : Fin n × Fin 3) (h : turn es[j] (p.1, p.2) = (q.1.val, q.2.val)) : T e p = q := by
      have := (hT e p es[j] (by simp [e, layers])).symm.trans h
      simpa [Prod.ext_iff, Fin.ext_iff] using this
    have hab : T e (a, c a) = (b, c a) := ht _ _ (by simp [turn, a, b])
    have hba : T e (b, c a) = (a, c a) := ht _ _ (by simp [turn, a, b, h₃.symm])
    have := hc e (by simp [e, Fin.ext_iff]) (a, c a) (by rw [hab, hba]) rfl
    rw [hab] at this
    simpa only [h₁, h₂, dite_true] using this.symm
  · rintro ⟨c, hc⟩
    refine exists_cover inj (c := fun x => c x) fun e p hp => ?_
    obtain ⟨d, hd⟩ := exists_layer n e
    have hd' := List.mem_of_getElem? hd
    simp only [layers, List.mem_cons] at hd'
    have h := turn_color (c := c) (d := d) (p := (p.1, p.2))
      (by rcases hd' with h | h | h | h
          exacts [.inl h, .inl h, .inl h, .inr (hc _ h)]) p.1.isLt (congrArg Fin.val hp)
    rw [hT e p _ hd] at h
    exact fun he => h (congrArg Fin.val he)

/-! ## Polynomial time -/

section Poly

open PolyRaw (pair fst snd natAdd natMul natSub natEq const singleton cons append listMap
  listFlatMap rangeLength)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyIfEq {f g : α → ℕ} {u v : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw fun a => if f a = g a then u a else v a :=
  (PolyRaw.ite ((pair hf hg).comp natEq) hu hv).congr fun a => by simp

private theorem polyProduct {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a ×ˢ g a :=
  listFlatMap (f := fun a b => (g a).map (Prod.mk b)) hf
    (listMap (f := fun (q : α × β) c => (q.2, c)) (fst.comp hg) (pair (fst.comp snd) snd))

private theorem polyTurn {d p : α → Edge} (hd : PolyRaw d) (hp : PolyRaw p) :
    PolyRaw fun a => turn (d a) (p a) :=
  polyIfEq (hp.comp fst) (hd.comp fst) (pair (hd.comp snd) (hp.comp snd))
    (polyIfEq (hp.comp fst) (hd.comp snd) (pair (hd.comp fst) (hp.comp snd))
      (pair (hp.comp fst) ((pair (natAdd (hp.comp snd) (const 1)) (const 3)).comp
        BinaryNatArith.natMod_raw)))

private theorem polyCell {n e : α → ℕ} {p : α → Edge} (hn : PolyRaw n) (he : PolyRaw e)
    (hp : PolyRaw p) : PolyRaw fun a => cell (n a) (e a) (p a) :=
  natAdd (natAdd (hp.comp snd) (natMul (const 3) (hp.comp fst))) (natMul (natMul hn (const 3)) he)

private theorem polyHub {n m x : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (hx : PolyRaw x) :
    PolyRaw fun a => hub (n a) (m a) (x a) :=
  natAdd (natMul (natAdd hm (const 3)) (natMul hn (const 3))) hx

private theorem polyInto {n m e : α → ℕ} {d p : α → Edge} (hn : PolyRaw n) (hm : PolyRaw m)
    (hd : PolyRaw d) (he : PolyRaw e) (hp : PolyRaw p) :
    PolyRaw fun a => into (n a) (m a) (d a) (e a) (p a) := by
  have ht := polyTurn hd hp
  have hc := polyCell hn he hp
  exact cons (pair (polyCell hn (polyIfEq he (const 0) (natAdd hm (const 2))
    (natSub he (const 1))) ht) hc) (singleton (pair (polyIfEq he (const 0)
      (polyHub hn hm (ht.comp fst)) (polyCell hn he ht)) hc))

-- The number of vertices is given in unary, as the length of a bit string.
private abbrev Input := List Bool × List Edge

private theorem polyDigraph : PolyRaw fun a : Input => digraph a.1.length a.2 := by
  have hn : PolyRaw fun a : Input => a.1.length := fst.comp PolyRaw.length
  have hm : PolyRaw fun a : Input => a.2.length := snd.comp PolyRaw.length
  have hr : PolyRaw fun a : Input => List.range a.1.length ×ˢ List.range 3 :=
    polyProduct (fst.comp rangeLength) (const _)
  have hl : PolyRaw fun a : Input => layers a.1.length a.2 :=
    cons (pair hn hn) (cons (pair hn hn) (cons (pair hn hn) snd))
  have cells := listFlatMap (f := fun (a : Input) (t : (Edge × ℕ) × Edge) =>
      into a.1.length a.2.length t.1.1 t.1.2 t.2) (polyProduct (hl.comp PolyRaw.zipIdx) hr)
    (polyInto (fst.comp hn) (fst.comp hm) ((snd.comp fst).comp fst) ((snd.comp fst).comp snd)
      (snd.comp snd))
  have hubs := listMap (f := fun (a : Input) (p : Edge) =>
      (cell a.1.length 0 p, hub a.1.length a.2.length p.1)) hr
    (pair (polyCell (fst.comp hn) (const 0) snd) (polyHub (fst.comp hn) (fst.comp hm)
      (snd.comp fst)))
  exact pair (polyHub hn hm hn) (append cells hubs)

end Poly

/-! ## The reduction -/

open FrameLoop GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- If `x` is the unary encoding of a graph, `convF x` is the binary encoding of a graph that is
-- 3-colorable exactly when the first one is, and whose vertices are below the length of
-- `bitEncode x`.
private def load (x : List Bool) : List Bool :=
  delimit (bitEncode (bitEncode x)) ++ firstFrame (afterFrame (convF x))

private theorem polyLoad : IsPolyTime load :=
  polyPack (polyEncode.comp polyEncode)
    ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private theorem load_encodeE (n : ℕ) (es : List Edge) :
    load (encodeE n es) = bitEncode (bitEncode (encodeE n es), gad n es) := by
  rw [load, convF_encodeE, target]
  simp only [PolyRaw.encode_pair, afterFrame_delimit, firstFrame_delimit]

private theorem size_le (n : ℕ) (es : List Edge) :
    n + 3 * es.length ≤ (bitEncode (encodeE n es)).length := by
  have h := List.length_le_sum_of_one_le (es.map fun e => e.1 + (e.2 + 1 + 1))
    (by simp; omega)
  rw [length_bitEncode_bits]
  simp [encodeE, List.length_flatMap] at h ⊢
  omega

/-- **SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT13] (Valiant, unpublished);
Manthey (2008). -/
public theorem satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoHamiltonianSubgraphsDec := by
  obtain ⟨F, hF, he⟩ := polyDigraph
  refine ⟨F ∘ load ∘ reduceCol, (isPolyTime_reduceCol.comp polyLoad).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hs := size_le n es
  have hd : ∀ e ∈ gad n es, e.1 < (bitEncode (encodeE n es)).length ∧
      e.2 < (bitEncode (encodeE n es)).length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(ht e he).1.trans_le hs, (ht e he).2.1.trans_le hs, (ht e he).2.2⟩
  rw [satDec_eq_col3Dec_reduceCol, comp_apply, comp_apply, hx, load_encodeE, he,
    ← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, partitionIntoHamiltonianSubgraphsDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, wellFormed_digraph hd, true_and]
  exact (colorable_iff_exists_colProper ht).trans (feasible_digraph hd).symm

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs
