/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CographEdgeDeletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSet.Hardness
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-!
# SAT reduces to COGRAPH EDGE DELETION

SAT reduces to DOMINATING SET through CLIQUE, INDEPENDENT SET and VERTEX COVER. This module reduces
DOMINATING SET to COGRAPH EDGE DELETION. The formal proof is written here. For the underlying
NP-hardness result: El-Mallah and Colbourn (1988), as recorded by Natanzon, Shamir and Sharan
(2001).

Let `D` be a graph with `n` vertices and `m` edges. Replace every edge `uv` of `D` by a path
`u, a, b, c, v` through three new vertices.

* A `P₄`-free subgraph `H` of the new graph misses an edge of every path. If it misses only one
  edge of a path, this is `ab` or `bc`; say it is `ab`. Then `v` has no neighbour in `H` except
  `c`, since `b`, `c`, `v` and another neighbour of `v` would form an induced path. We say that
  `u` dominates `v`. Each vertex is dominated through at most one path, and a vertex that dominates
  another one is not dominated itself. If `H` misses at most `2 * m + k - n` edges, it misses only
  one edge of at least `n - k` paths, so the vertices that are not dominated form a dominating set
  of `D` with at most `k` elements.
* Conversely, let `S` be a dominating set of `D` with at most `k` elements. Choose for each vertex
  `v` outside `S` a neighbour `u` in `S`, and delete the edge `ab` of the path of `uv`. On every
  other path delete the two outer edges `ua` and `cv`. This deletes at most `2 * m + k - n` edges,
  and every remaining edge has an endpoint of degree one, so no induced `P₄` remains.

If the input lists an edge twice or in both directions, contains a loop, or has `2 * m + k < n`,
so that no dominating set is small enough, the pair `(0, 0)` is added to the new edge list, which
makes the output malformed. An endpoint out of range stays out of range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open SimpleGraph Function

/-! ### Subdividing every edge three times -/

section Subdivision

variable {V W I : Type*}

private theorem pathFree_of_pendant {H : SimpleGraph V}
    (h : ∀ x y, H.Adj x y → (∀ z, H.Adj x z → z = y) ∨ ∀ z, H.Adj y z → z = x) :
    ¬ (pathGraph 4).IsIndContained H := by
  rintro ⟨f⟩
  have adj (i j : Fin 4) (hij : (pathGraph 4).Adj i j) : H.Adj (f i) (f j) :=
    f.map_adj_iff.mpr hij
  rcases h _ _ (adj 1 2 (by decide)) with h | h
  · exact absurd (f.injective (h _ (adj 1 0 (by decide)))) (by decide)
  · exact absurd (f.injective (h _ (adj 2 3 (by decide)))) (by decide)

-- It is enough that the chords are missing from a larger graph `G`.
private theorem not_path {G H : SimpleGraph V} (hle : H ≤ G)
    (hp : ¬ (pathGraph 4).IsIndContained H) {w x y z : V} (wx : H.Adj w x) (xy : H.Adj x y)
    (yz : H.Adj y z) (wy : ¬ G.Adj w y) (xz : ¬ G.Adj x z) (wz : ¬ G.Adj w z) : False := by
  have chord {a b : V} (h : ¬ G.Adj a b) : ¬ H.Adj a b ∧ ¬ H.Adj b a :=
    ⟨fun h' => h (hle h'), fun h' => h (hle h'.symm)⟩
  have hf : ∀ i j : Fin 4,
      H.Adj (![w, x, y, z] i) (![w, x, y, z] j) ↔ (pathGraph 4).Adj i j := by
    simp [Fin.forall_fin_succ, pathGraph_adj, wx, wx.symm, xy, xy.symm, yz, yz.symm, chord wy,
      chord xz, chord wz]
  -- Different vertices of the path have different neighbours.
  have rows : ∀ i j : Fin 4, i = j ∨ ∃ k, ¬ ((pathGraph 4).Adj i k ↔ (pathGraph 4).Adj j k) := by
    decide
  refine hp ⟨⟨⟨_, fun i j hij => (rows i j).resolve_right fun ⟨k, hk⟩ => hk ?_⟩, hf _ _⟩⟩
  rw [← hf, ← hf]
  exact iff_of_eq (congrArg (H.Adj · _) hij)

-- Names of the vertices of the paths: the original vertices, the vertex next to the end `b` of
-- the edge `i`, and the middle vertex of the path of `i`.
private abbrev orig (φ : W ⊕ I × Bool ⊕ I → V) (w : W) : V := φ (.inl w)

private abbrev near (φ : W ⊕ I × Bool ⊕ I → V) (p : I × Bool) : V := φ (.inr (.inl p))

private abbrev mid (φ : W ⊕ I × Bool ⊕ I → V) (i : I) : V := φ (.inr (.inr i))

/-- `G` arises from `D` by replacing every edge by a path of length four, up to isolated vertices
of `G`. The edges of `D` are indexed by `I`, possibly with repetitions, and `e i b` for
`b = false, true` are the ends of the edge `i`. -/
private structure Subdivides (e : I → Bool → W) (φ : W ⊕ I × Bool ⊕ I → V)
    (D : SimpleGraph W) (G : SimpleGraph V) : Prop where
  inj : Injective φ
  base : ∀ u v, D.Adj u v ↔ ∃ i b, e i b = u ∧ e i (!b) = v
  adj : ∀ x y, G.Adj x y ↔ ∃ i b,
    s(x, y) = s(orig φ (e i b), near φ (i, b)) ∨ s(x, y) = s(near φ (i, b), mid φ i)

namespace Subdivides

variable {e : I → Bool → W} {φ : W ⊕ I × Bool ⊕ I → V} {D : SimpleGraph W} {G : SimpleGraph V}
  (h : Subdivides e φ D G)
include h

private theorem ends_ne (i : I) (b : Bool) : e i b ≠ e i (!b) :=
  ((h.base _ _).mpr ⟨i, b, rfl, rfl⟩).ne

private theorem of_orig {w : W} {z : V} (hz : G.Adj (orig φ w) z) :
    ∃ i b, e i b = w ∧ z = near φ (i, b) := by
  obtain ⟨i, b, h'⟩ := (h.adj _ _).mp hz
  simp only [Sym2.eq_iff, h.inj.eq_iff, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at h'
  exact ⟨i, b, h'.1.symm, h'.2⟩

private theorem of_near {p : I × Bool} {z : V} (hz : G.Adj (near φ p) z) :
    z = orig φ (e p.1 p.2) ∨ z = mid φ p.1 := by
  obtain ⟨i, b, h'⟩ := (h.adj _ _).mp hz
  simp only [Sym2.eq_iff, h.inj.eq_iff, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and,
    false_or, or_false] at h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inl rfl, .inr rfl]

private theorem of_mid {i : I} {z : V} (hz : G.Adj (mid φ i) z) : ∃ b, z = near φ (i, b) := by
  obtain ⟨j, b, h'⟩ := (h.adj _ _).mp hz
  simp only [Sym2.eq_iff, h.inj.eq_iff, Sum.inr.injEq, reduceCtorEq, false_and, false_or] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨b, rfl⟩

/-- Given a dominating set `S`, choose for each vertex outside `S` the path of an edge to `S`.
There is a `P₄`-free subgraph missing one edge of each chosen path and two edges of every other. -/
private theorem exists_deletion [Fintype W] [Fintype I] {S : Finset W}
    (hS : ∀ v, v ∈ S ∨ ∃ u ∈ S, D.Adj u v) :
    ∃ H ≤ G, (G.edgeSet \ H.edgeSet).ncard + Fintype.card W ≤ 2 * Fintype.card I + S.card ∧
      ¬ (pathGraph 4).IsIndContained H := by
  classical
  -- Choose for each `v ∉ S` an edge from `v` to `S`, as a pair `(i, b)` with `e i b = v`.
  have pick (v : {v // v ∉ S}) : ∃ p : I × Bool, e p.1 p.2 = v ∧ e p.1 (!p.2) ∈ S := by
    obtain ⟨u, hu, ha⟩ := (hS v).resolve_left v.2
    obtain ⟨i, b, h₁, h₂⟩ := (h.base _ _).mp ha.symm
    exact ⟨(i, b), h₁, h₂ ▸ hu⟩
  choose f hf hfS using pick
  have hinj : Injective f := fun v w hvw => Subtype.ext (by rw [← hf v, ← hf w, hvw])
  let R : Set (I × Bool) := Set.range f
  have hR {i b} (hp : (i, b) ∈ R) : e i b ∉ S ∧ e i (!b) ∈ S := by
    obtain ⟨v, hv⟩ := hp
    have h₁ := hf v
    have h₂ := hfS v
    rw [hv] at h₁ h₂
    exact ⟨h₁ ▸ v.2, h₂⟩
  have uniq {p q : I × Bool} (hp : p ∈ R) (hq : q ∈ R) (he : e p.1 p.2 = e q.1 q.2) : p = q := by
    obtain ⟨v, rfl⟩ := hp
    obtain ⟨w, rfl⟩ := hq
    rw [hf, hf] at he
    rw [Subtype.ext he]
  let del (p : I × Bool) : Sym2 V :=
    if (p.1, !p.2) ∈ R then s(near φ p, mid φ p.1) else s(orig φ (e p.1 p.2), near φ p)
  let H := G.deleteEdges (del '' Rᶜ)
  have hle : H ≤ G := deleteEdges_le _
  have kept {x y} (hxy : H.Adj x y) {p : I × Bool} (hp : p ∉ R) : s(x, y) ≠ del p :=
    fun he => (deleteEdges_adj.mp hxy).2 ⟨p, hp, he.symm⟩
  have inner {i b} (ha : H.Adj (near φ (i, b)) (mid φ i)) : (i, !b) ∉ R := fun hr =>
    kept ha (p := (i, b)) (fun hr' => (hR hr').1 (by simpa using (hR hr).2))
      (ite_eq_left hr).symm
  have outer {i b} (ha : H.Adj (orig φ (e i b)) (near φ (i, b))) :
      (i, b) ∈ R ∨ (i, !b) ∈ R := by
    by_contra! hr
    exact kept ha hr.1 (ite_eq_right hr.2).symm
  refine ⟨H, hle, ?_, pathFree_of_pendant fun x y hxy => ?_⟩
  · have h₁ : (G.edgeSet \ H.edgeSet).ncard ≤ Rᶜ.ncard := by
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
        (Set.ncard_image_le (f := del) (Set.toFinite _))
      rw [edgeSet_deleteEdges, Set.sdiff_sdiff_right_self]
      exact Set.inter_subset_right
    have h₂ := Set.ncard_add_ncard_compl R
    have h₃ : R.ncard + S.card = Fintype.card W := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_coe]
      exact Nat.sub_add_cancel S.card_le_univ
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool] at h₂
    omega
  · have onOuter {i b} (ha : H.Adj (orig φ (e i b)) (near φ (i, b))) :
        (∀ z, H.Adj (orig φ (e i b)) z → z = near φ (i, b)) ∨
          ∀ z, H.Adj (near φ (i, b)) z → z = orig φ (e i b) := by
      by_cases hr : (i, b) ∈ R
      · refine .inl fun z hz => ?_
        obtain ⟨j, c, hj, rfl⟩ := h.of_orig (hle hz)
        rw [← hj] at hz
        rcases outer hz with hc | hc
        · rw [uniq hc hr hj]
        · exact absurd (by simpa using (hR hc).2) (hj ▸ (hR hr).1)
      · refine .inr fun z hz => (h.of_near (hle hz)).resolve_right ?_
        rintro rfl
        exact inner hz ((outer ha).resolve_left hr)
    have onInner {i b} (ha : H.Adj (near φ (i, b)) (mid φ i)) :
        (∀ z, H.Adj (near φ (i, b)) z → z = mid φ i) ∨
          ∀ z, H.Adj (mid φ i) z → z = near φ (i, b) := by
      by_cases hr : (i, b) ∈ R
      · refine .inr fun z hz => ?_
        obtain ⟨c, rfl⟩ := h.of_mid (hle hz)
        by_cases hc : c = b
        · rw [hc]
        · exact absurd hr (by simpa [Bool.eq_not.mpr hc] using inner hz.symm)
      · refine .inl fun z hz => (h.of_near (hle hz)).resolve_left ?_
        rintro rfl
        exact (outer hz.symm).elim hr (inner ha)
    obtain ⟨i, b, h' | h'⟩ := (h.adj _ _).mp (hle hxy) <;>
      rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [onOuter hxy, (onOuter hxy.symm).symm, onInner hxy, (onInner hxy.symm).symm]

/-- A `P₄`-free subgraph misses at least one edge of each path. The vertices that are not dominated
through a path missing only one edge form a dominating set. -/
private theorem exists_dominating [Finite V] [Fintype W] [Fintype I] {H : SimpleGraph V}
    (hle : H ≤ G) (hp : ¬ (pathGraph 4).IsIndContained H) {k : ℕ}
    (hc : (G.edgeSet \ H.edgeSet).ncard + Fintype.card W ≤ 2 * Fintype.card I + k) :
    ∃ S : Finset W, S.card ≤ k ∧ ∀ v, v ∈ S ∨ ∃ u ∈ S, D.Adj u v := by
  classical
  have orig_mid (w i) : ¬ G.Adj (orig φ w) (mid φ i) := by simp [h.adj, h.inj.eq_iff]
  have near_near (p q) : ¬ G.Adj (near φ p) (near φ q) := by simp [h.adj, h.inj.eq_iff]
  have cross (i b) : ¬ G.Adj (orig φ (e i b)) (near φ (i, !b)) := fun ha => by
    obtain ⟨j, c, hj, h'⟩ := h.of_orig ha
    obtain ⟨rfl, rfl⟩ : i = j ∧ (!b) = c := by simpa [h.inj.eq_iff] using h'
    exact h.ends_ne _ _ hj.symm
  let outer (p : I × Bool) := H.Adj (orig φ (e p.1 p.2)) (near φ p)
  let inner (p : I × Bool) := H.Adj (near φ p) (mid φ p.1)
  have leaf {p} (h₁ : outer p) (h₂ : inner p) {z} (hz : H.Adj (orig φ (e p.1 p.2)) z) :
      z = near φ p := by
    obtain ⟨i, b⟩ := p
    obtain ⟨j, c, hj, rfl⟩ := h.of_orig (hle hz)
    by_contra hne
    refine not_path hle hp h₂.symm h₁.symm hz (fun ha => orig_mid _ _ ha.symm) (near_near _ _)
      fun ha => ?_
    obtain ⟨d, h'⟩ := h.of_mid ha
    obtain ⟨rfl, rfl⟩ : j = i ∧ c = d := by simpa [h.inj.eq_iff] using h'
    obtain rfl : c = !b := Bool.eq_not.mpr fun hcb => hne (by rw [hcb])
    exact h.ends_ne _ _ hj.symm
  have full (i b) (h₁ : outer (i, b)) (h₂ : inner (i, b)) : ¬ inner (i, !b) := fun h₃ =>
    not_path hle hp h₁ h₂ h₃.symm (orig_mid _ _) (near_near _ _) (cross _ _)
  -- `(i, b) ∈ L` when `e i b` is dominated through the path of `i`.
  let L := Finset.univ.filter fun p : I × Bool => outer p ∧ inner p ∧ outer (p.1, !p.2)
  have hL {p} : p ∈ L ↔ outer p ∧ inner p ∧ outer (p.1, !p.2) := by simp [L]
  refine ⟨(L.image fun p => e p.1 p.2)ᶜ, ?_, fun v => ?_⟩
  · have inj : Set.InjOn (fun p : I × Bool => e p.1 p.2) L := fun p hp q hq he => by
      have ha : H.Adj (orig φ (e p.1 p.2)) (near φ q) := by
        rw [show e p.1 p.2 = e q.1 q.2 from he]
        exact (hL.mp hq).1
      simpa [h.inj.eq_iff] using (leaf (hL.mp hp).1 (hL.mp hp).2.1 ha).symm
    let A := Finset.univ.filter fun p => ¬ outer p
    let B := Finset.univ.filter fun p => ¬ inner p
    have h₁ : 2 * Fintype.card I ≤ A.card + B.card + L.card := by
      simp only [A, B, L, Finset.card_filter, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      calc 2 * Fintype.card I = ∑ _ : I, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h₁ := full i true
          have h₂ := full i false
          simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h₁ h₂ ⊢
          by_cases a : outer (i, true) <;> by_cases b : outer (i, false) <;>
            by_cases c : inner (i, true) <;> by_cases d : inner (i, false) <;>
              simp only [a, b, c, d, not_true, not_false_iff, imp_false, false_imp_iff,
                true_imp_iff] at h₁ h₂ ⊢ <;> decide
    have h₂ : A.card + B.card ≤ (G.edgeSet \ H.edgeSet).ncard := by
      rw [← Finset.card_disjSum, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (Sum.elim (fun p => s(orig φ (e p.1 p.2), near φ p))
        fun p => s(near φ p, mid φ p.1)) ?_ ?_ (Set.toFinite _)
      · rintro (p | p) hq
        · exact ⟨(h.adj _ _).mpr ⟨p.1, p.2, .inl rfl⟩, by simpa [A] using hq⟩
        · exact ⟨(h.adj _ _).mpr ⟨p.1, p.2, .inr rfl⟩, by simpa [B] using hq⟩
      · rintro (p | p) - (q | q) - hpq <;> simp_all [h.inj.eq_iff]
    rw [Finset.card_compl, Finset.card_image_of_injOn inj]
    omega
  · by_cases hv : v ∈ L.image fun p => e p.1 p.2
    · obtain ⟨⟨i, b⟩, hp, rfl⟩ := Finset.mem_image.mp hv
      refine .inr ⟨e i (!b), Finset.mem_compl.mpr fun hu => ?_,
        (h.base _ _).mpr ⟨i, !b, rfl, by simp⟩⟩
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hu
      obtain ⟨h₁, h₂, h₃⟩ := hL.mp hp
      obtain ⟨h₄, h₅, -⟩ := hL.mp hq
      have : near φ (i, !b) = near φ q := leaf h₄ h₅ (by rw [he]; exact h₃)
      obtain rfl : (i, !b) = q := by simpa [h.inj.eq_iff] using this
      exact full i b h₁ h₂ h₅
    · exact .inl (Finset.mem_compl.mpr hv)

end Subdivides

end Subdivision

/-! ### The new instance -/

open DominatingSet (DominatingSetInstance DominatingSetFeasible dominatingSetDec)

private abbrev Edges := List (ℕ × ℕ)

-- The path of the edge `p.1` at position `p.2` among `m` edges. The original vertex `w` becomes
-- `3 * m + w`, so an endpoint out of range stays out of range.
private def links (m : ℕ) (p : (ℕ × ℕ) × ℕ) : Edges :=
  [(3 * m + p.1.1, 3 * p.2), (3 * p.2, 3 * p.2 + 1), (3 * m + p.1.2, 3 * p.2 + 2),
    (3 * p.2 + 2, 3 * p.2 + 1)]

private def subdivide (E : Edges) : Edges := E.zipIdx.flatMap (links E.length)

private theorem mem_links {m : ℕ} {p : (ℕ × ℕ) × ℕ} {x y : ℕ} : (x, y) ∈ links m p ↔
    (x = 3 * m + p.1.1 ∧ y = 3 * p.2) ∨ (x = 3 * p.2 ∧ y = 3 * p.2 + 1) ∨
      (x = 3 * m + p.1.2 ∧ y = 3 * p.2 + 2) ∨ (x = 3 * p.2 + 2 ∧ y = 3 * p.2 + 1) := by
  simp [links]

private theorem mem_subdivide {E : Edges} {a : ℕ × ℕ} :
    a ∈ subdivide E ↔ ∃ i : Fin E.length, a ∈ links E.length (E[i], i) := by
  simp only [subdivide, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨u, v, i, ⟨hi, he⟩, h⟩
    exact ⟨⟨i, hi⟩, he ▸ h⟩
  · rintro ⟨i, h⟩
    exact ⟨_, _, i, ⟨i.isLt, rfl⟩, h⟩

private theorem subdivide_wellFormed {n K : ℕ} {E : Edges} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    WellFormed (3 * E.length + n, subdivide E, K) := by
  refine ⟨?_, ?_⟩
  · change (subdivide E).Nodup
    rw [subdivide, List.nodup_flatMap, List.pairwise_iff_getElem]
    refine ⟨fun p _ => by simp [links], ?_⟩
    rintro i j hi hj hij ⟨x, y⟩ ha hb
    rw [List.getElem_zipIdx, mem_links] at ha hb
    dsimp only at ha hb
    omega
  · rintro ⟨x, y⟩ ha
    obtain ⟨i, h⟩ := mem_subdivide.mp ha
    have := hE _ (List.getElem_mem i.isLt)
    rw [mem_links] at h
    dsimp only [Fin.getElem_fin] at h ⊢
    refine ⟨by omega, by omega, by omega, fun hb => ?_⟩
    obtain ⟨j, h'⟩ := mem_subdivide.mp hb
    rw [mem_links] at h'
    dsimp only at h'
    omega

-- The names of the vertices as numbers.
private def label (m n : ℕ) : Fin n ⊕ Fin m × Bool ⊕ Fin m → Fin (3 * m + n)
  | .inl w => ⟨3 * m + w, by omega⟩
  | .inr (.inl (i, b)) => ⟨3 * i + 2 * b.toNat, by cases b <;> simp <;> omega⟩
  | .inr (.inr i) => ⟨3 * i + 1, by omega⟩

private theorem label_injective (m n : ℕ) : Injective (label m n) := by
  rintro (v | ⟨i, _ | _⟩ | i) (w | ⟨j, _ | _⟩ | j) h <;>
    simp [label, Fin.ext_iff] at h ⊢ <;> omega

private def ends {n : ℕ} {E : Edges} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (i : Fin E.length) :
    Bool → Fin n
  | false => ⟨E[i].1, (hE _ (List.getElem_mem i.isLt)).1⟩
  | true => ⟨E[i].2, (hE _ (List.getElem_mem i.isLt)).2⟩

private theorem subdivides {n k K : ℕ} {E : Edges} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : Subdivides (ends hE) (label E.length n)
      (DominatingSet.Graph (n, E, k)) (Graph (3 * E.length + n, subdivide E, K)) where
  inj := label_injective _ _
  base u v := by
    refine (fromRel_adj _ _ _).trans ⟨?_, ?_⟩
    · rintro ⟨-, h | h⟩ <;> obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp h
      · exact ⟨⟨i, hi⟩, false, by simp [ends, h], by simp [ends, h]⟩
      · exact ⟨⟨i, hi⟩, true, by simp [ends, h], by simp [ends, h]⟩
    · rintro ⟨i, b, rfl, rfl⟩
      have hi := hne _ (List.getElem_mem i.isLt)
      cases b
      · exact ⟨by simpa [ends] using hi, .inl (by simp [ends])⟩
      · exact ⟨by simpa [ends] using hi.symm, .inr (by simp [ends])⟩
  adj x y := by
    have mem (x y : Fin (3 * E.length + n)) : (x.val, y.val) ∈ subdivide E ↔ ∃ i b,
        (x = orig (label E.length n) (ends hE i b) ∧ y = near (label E.length n) (i, b)) ∨
          (x = near (label E.length n) (i, b) ∧ y = mid (label E.length n) i) := by
      simp [mem_subdivide, mem_links, Fin.ext_iff, label, ends, or_assoc]
    refine (fromRel_adj _ _ _).trans ?_
    simp only [mem, ← exists_or, Sym2.eq_iff]
    constructor
    · rintro ⟨-, i, b, h⟩
      exact ⟨i, b, by tauto⟩
    · rintro ⟨i, b, h⟩
      refine ⟨?_, i, b, by tauto⟩
      rintro rfl
      rcases h with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simpa [(label_injective _ _).eq_iff] using h₁.symm.trans h₂

private theorem feasible_iff {n k : ℕ} {E : Edges} (hE : DominatingSet.WellFormed (n, E, k)) :
    (n ≤ 2 * E.length + k ∧ CographEdgeDeletionFeasible
      (3 * E.length + n, subdivide E, 2 * E.length + k - n)) ↔
      DominatingSetFeasible (n, E, k) := by
  have h := subdivides (k := k) (K := 2 * E.length + k - n)
    (fun e he => ⟨(hE.2 e he).1, (hE.2 e he).2.1⟩) fun e he => (hE.2 e he).2.2.1
  constructor
  · rintro ⟨hn, H, hle, hc, hp⟩
    refine h.exists_dominating hle hp ?_
    simp only [Fintype.card_fin] at hc ⊢
    omega
  · rintro ⟨S, hS, hd⟩
    obtain ⟨H, hle, hc, hp⟩ := h.exists_deletion hd
    simp only [Fintype.card_fin] at hS hc
    exact ⟨by omega, H, hle, by dsimp only; omega, hp⟩

/-! ### Malformed instances -/

-- The edges at two positions are equal, or one is the reversal of the other. A loop is its own
-- reversal.
private def clash (p q : (ℕ × ℕ) × ℕ) : Bool :=
  (decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2) && !decide (p.2 = q.2)) ||
    (decide (p.1.1 = q.1.2) && decide (p.1.2 = q.1.1))

-- One loop if the budget is too small for any dominating set, and one for each clash.
private def loops (i : DominatingSetInstance) : Edges :=
  (if decide (2 * i.2.1.length + i.2.2 < i.1) then [(0, 0)] else []) ++
    i.2.1.zipIdx.flatMap fun p => i.2.1.zipIdx.flatMap fun q => if clash p q then [(0, 0)] else []

-- The reduction on decoded instances.
private def target (i : DominatingSetInstance) : CographEdgeDeletionInstance :=
  (3 * i.2.1.length + i.1, subdivide i.2.1 ++ loops i, 2 * i.2.1.length + i.2.2 - i.1)

private theorem eq_of_mem_loops {i : DominatingSetInstance} {a : ℕ × ℕ} (h : a ∈ loops i) :
    a = (0, 0) := by
  simp only [loops, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨p, -, q, -, h⟩ <;> split at h <;> simp_all

private theorem loops_eq_nil {n k : ℕ} {E : Edges} : loops (n, E, k) = [] ↔
    n ≤ 2 * E.length + k ∧ E.Nodup ∧ ∀ e ∈ E, (e.2, e.1) ∉ E := by
  have hc : (∀ p ∈ E.zipIdx, ∀ q ∈ E.zipIdx, clash p q = false) ↔
      E.Nodup ∧ ∀ e ∈ E, (e.2, e.1) ∉ E := by
    simp only [List.forall_mem_iff_getElem, List.getElem_zipIdx, List.length_zipIdx, Nat.zero_add]
    constructor
    · refine fun h => ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij he => ?_,
        fun i hi hs => ?_⟩
      · simpa [clash, he, hij.ne] using h i hi j hj
      · obtain ⟨j, hj, hs⟩ := List.mem_iff_getElem.mp hs
        simpa [clash, hs] using h i hi j hj
    · rintro ⟨hn, hs⟩ i hi j hj
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [clash, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h
      rcases h with ⟨h, hij⟩ | h
      · exact hij (hn.getElem_inj_iff.mp (Prod.ext h.1 h.2))
      · exact hs j hj ((Prod.ext h.1 h.2 : E[i] = (E[j].2, E[j].1)) ▸ List.getElem_mem hi)
  rw [← hc]
  simp [loops, List.flatMap_eq_nil_iff]

private theorem target_eq {n k : ℕ} {E : Edges} (hn : n ≤ 2 * E.length + k)
    (hE : DominatingSet.WellFormed (n, E, k)) :
    target (n, E, k) = (3 * E.length + n, subdivide E, 2 * E.length + k - n) := by
  simp [target, loops_eq_nil.mpr ⟨hn, hE.1, fun e he => (hE.2 e he).2.2.2⟩]

private theorem target_wellFormed_iff {n k : ℕ} {E : Edges} : WellFormed (target (n, E, k)) ↔
    n ≤ 2 * E.length + k ∧ DominatingSet.WellFormed (n, E, k) := by
  constructor
  · intro h
    have hl : loops (n, E, k) = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      have := (h.2 a (List.mem_append_right _ ha)).2.2.1
      rw [eq_of_mem_loops ha] at this
      exact this rfl
    obtain ⟨hn, hd, hs⟩ := loops_eq_nil.mp hl
    refine ⟨hn, hd, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have bound {a} (ha : a ∈ links E.length (E[i], i)) : a.1 < 3 * E.length + n :=
      (h.2 a (List.mem_append_left _ (mem_subdivide.mpr ⟨⟨i, hi⟩, ha⟩))).1
    have h₁ := bound (a := (3 * E.length + E[i].1, 3 * i)) (by simp [links])
    have h₂ := bound (a := (3 * E.length + E[i].2, 3 * i + 2)) (by simp [links])
    dsimp only at h₁ h₂ ⊢
    exact ⟨by omega, by omega,
      fun h' => hs _ he ((Prod.ext h' h'.symm : E[i] = (E[i].2, E[i].1)) ▸ he), hs _ he⟩
  · rintro ⟨hn, hE⟩
    rw [target_eq hn hE]
    exact subdivide_wellFormed fun e he => ⟨(hE.2 e he).1, (hE.2 e he).2.1⟩

private theorem target_correct (i : DominatingSetInstance) :
    DominatingSet.WellFormed i ∧ DominatingSetFeasible i ↔
      WellFormed (target i) ∧ CographEdgeDeletionFeasible (target i) := by
  obtain ⟨n, E, k⟩ := i
  rw [target_wellFormed_iff]
  constructor
  · rintro ⟨hE, hf⟩
    obtain ⟨hn, hf⟩ := (feasible_iff hE).mpr hf
    exact ⟨⟨hn, hE⟩, by rwa [target_eq hn hE]⟩
  · rintro ⟨⟨hn, hE⟩, hf⟩
    rw [target_eq hn hE] at hf
    exact ⟨hE, (feasible_iff hE).mp ⟨hn, hf⟩⟩

/-! ### Polynomial time -/

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub natLt natEq const singleton cons
  append nil listFlatMapIdx boolOp)

private theorem polyLinks : PolyRaw fun x : ℕ × (ℕ × ℕ) × ℕ => links x.1 x.2 := by
  have hm : PolyRaw fun x : ℕ × (ℕ × ℕ) × ℕ => 3 * x.1 := natMul (const 3) fst
  have hi : PolyRaw fun x : ℕ × (ℕ × ℕ) × ℕ => 3 * x.2.2 := natMul (const 3) snd_snd
  have hu : PolyRaw fun x : ℕ × (ℕ × ℕ) × ℕ => x.2.1.1 := snd_fst.comp fst
  have hv : PolyRaw fun x : ℕ × (ℕ × ℕ) × ℕ => x.2.1.2 := snd_fst.comp snd
  have h₁ := natAdd hi (const 1)
  have h₂ := natAdd hi (const 2)
  exact cons (pair (natAdd hm hu) hi) (cons (pair hi h₁)
    (cons (pair (natAdd hm hv) h₂) (singleton (pair h₂ h₁))))

private theorem polyClash : PolyRaw fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => clash x.1 x.2 := by
  have test {f g : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun x => decide (f x = g x) := (pair hf hg).comp natEq
  have pu : PolyRaw fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => x.1.1.1 := (fst.comp fst).comp fst
  have pv : PolyRaw fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => x.1.1.2 := (fst.comp fst).comp snd
  have qu : PolyRaw fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => x.2.1.1 := snd_fst.comp fst
  have qv : PolyRaw fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => x.2.1.2 := snd_fst.comp snd
  exact boolOp or (boolOp (fun a b => a && !b) (boolOp and (test pu qu) (test pv qv))
    (test (fst.comp snd) snd_snd)) (boolOp and (test pu qv) (test pv qu))

private theorem polyBudget : PolyRaw fun i : DominatingSetInstance => 2 * i.2.1.length + i.2.2 :=
  natAdd (natMul (const 2) (snd_fst.comp PolyRaw.length)) snd_snd

private theorem polySubdivide : PolyRaw fun i : DominatingSetInstance => subdivide i.2.1 :=
  listFlatMapIdx (f := fun (i : DominatingSetInstance) p => links i.2.1.length p) snd_fst
    ((pair (fst.comp (snd_fst.comp PolyRaw.length)) snd).comp polyLinks)

private theorem polyLoops : PolyRaw loops := by
  have h₁ : PolyRaw fun i : DominatingSetInstance =>
      if decide (2 * i.2.1.length + i.2.2 < i.1) then [(0, 0)] else ([] : Edges) :=
    PolyRaw.ite ((pair polyBudget fst).comp natLt) (const _) nil
  have h₂ : PolyRaw fun x : DominatingSetInstance × (ℕ × ℕ) × ℕ =>
      x.1.2.1.zipIdx.flatMap fun q => if clash x.2 q then [(0, 0)] else ([] : Edges) :=
    listFlatMapIdx (h := fun x : DominatingSetInstance × (ℕ × ℕ) × ℕ => x.1.2.1)
      (f := fun x q => if clash x.2 q then [(0, 0)] else ([] : Edges)) (fst.comp snd_fst)
      (PolyRaw.ite ((pair (fst.comp snd) snd).comp polyClash) (const _) nil)
  exact append h₁ (listFlatMapIdx (f := fun (i : DominatingSetInstance) p =>
    i.2.1.zipIdx.flatMap fun q => if clash p q then [(0, 0)] else ([] : Edges)) snd_fst h₂)

private theorem polyTarget : PolyRaw target :=
  pair (natAdd (natMul (const 3) (snd_fst.comp PolyRaw.length)) fst)
    (pair (append polySubdivide polyLoops) (natSub polyBudget fst))

private theorem dominatingSetDec_polyManyOneRed_cographEdgeDeletionDec :
    Cslib.Complexity.PolyManyOneRed dominatingSetDec cographEdgeDeletionDec := by
  have hc : PolyCanonical DominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable DominatingSetInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
        FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  refine ⟨_, PolyRaw.decodeElim hc hd (polyTarget.comp
    ⟨_, KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩) [], fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := DominatingSetInstance) x with
  | none =>
    simp only [dominatingSetDec, hx, Option.elim_none]
    rfl
  | some i =>
    simp only [dominatingSetDec, hx, Option.elim_some, cographEdgeDeletionDec,
      BitstringEncoding.bitDecode_bitEncode]
    exact decide_eq_decide.mpr (target_correct i)

/-- **SAT reduces to COGRAPH EDGE DELETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: El-Mallah and Colbourn (1988), as recorded by Natanzon,
Shamir and Sharan (2001). -/
public theorem satDec_polyManyOneRed_cographEdgeDeletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cographEdgeDeletionDec :=
  satDec_polyManyOneRed_cliqueDec.trans <| cliqueDec_polyManyOneRed_indSetDec.trans <|
    indSetDec_polyManyOneRed_vertexCoverDec.trans <|
      DominatingSet.vertexCoverDec_polyManyOneRed_dominatingSet.trans
        dominatingSetDec_polyManyOneRed_cographEdgeDeletionDec

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
