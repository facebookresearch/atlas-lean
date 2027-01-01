/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP

A certificate for an instance `(n, xs, K)` is a pair of lists `(p, r)`: `p` is the order of the
vertices in the arrangement, and `r` gives each vertex a rank. On the decoded values, the verifier
`check` tests that `n` is one more than the length of `xs`, that the edge list is simple with
endpoints below `n`, and that every vertex other than `0` has a neighbor of smaller rank. Then the
graph is connected with `n - 1` edges, hence a tree. The verifier also tests that the weights and
`K` are positive, that `p` has `n` entries and contains every vertex, and that every cut of `p` has
weight at most `K`. A yes-instance has an accepted certificate in which the rank of each vertex is
its distance from `0`, and membership in NP follows from `mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp

private abbrev Edge := (ℕ × ℕ) × ℕ

/-! ### Certifying the tree -/

/-- A list of pairs without repetitions, with both ends of every pair below `n`, no loop, and no
pair listed in both orientations, has as many entries as its graph has edges. -/
private theorem edgeCount {n : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    Nat.card (edgeGraph n es).edgeSet = es.length := by
  classical
  let f : {e // e ∈ es} → (edgeGraph n es).edgeSet := fun ⟨e, he⟩ =>
    ⟨s((⟨e.1, (h e he).1⟩ : Fin n), (⟨e.2, (h e he).2.1⟩ : Fin n)), by
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun eq => (h e he).2.2.1 (congrArg Fin.val eq), Or.inl he⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
      have he := congrArg Subtype.val heq
      simp only [f, Sym2.eq_iff, Fin.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact ((h _ hab).2.2.2 hcd).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
        rcases he.2 with huv | hvu
        · exact ⟨⟨_, huv⟩, Subtype.ext rfl⟩
        · exact ⟨⟨_, hvu⟩, Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have hs : {e | e ∈ es} = (es.toFinset : Set (ℕ × ℕ)) := by ext; simp
  change Nat.card ↥{e | e ∈ es} = _
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-- The vertex `v` is `0`, or an entry of `es` joins it to a vertex of smaller rank. The rank of a
vertex is its entry in `r`, and `0` past the end of `r`. -/
private def descends (es : List (ℕ × ℕ)) (r : List ℕ) (v : ℕ) : Bool :=
  decide (v = 0) || es.any fun e =>
    (decide (e.1 = v) && decide (r.getD e.2 0 < r.getD v 0)) ||
      (decide (e.2 = v) && decide (r.getD e.1 0 < r.getD v 0))

private theorem descends_iff {es : List (ℕ × ℕ)} {r : List ℕ} {v : ℕ} :
    descends es r v = true ↔
      v = 0 ∨ ∃ u, ((v, u) ∈ es ∨ (u, v) ∈ es) ∧ r.getD u 0 < r.getD v 0 := by
  simp only [descends, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    Prod.exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, b, h, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩
    exacts [⟨b, .inl h, hr⟩, ⟨a, .inr h, hr⟩]
  · rintro ⟨u, h | h, hr⟩
    exacts [⟨v, u, h, .inl ⟨rfl, hr⟩⟩, ⟨u, v, h, .inr ⟨rfl, hr⟩⟩]

/-- If `0 < n`, both ends of every pair of `es` are below `n`, and every vertex below `n` passes
`descends` with the ranks `r`, then the graph of `es` on `n` vertices is connected. -/
private theorem connected_of_descends {n : ℕ} {es : List (ℕ × ℕ)} {r : List ℕ} (hn : 0 < n)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hr : ∀ v < n, descends es r v = true) :
    (edgeGraph n es).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨0, hn⟩, fun v => ?_⟩
  induction hk : r.getD v 0 using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    subst hk
    by_cases hv : v.val = 0
    · rw [show v = ⟨0, hn⟩ from Fin.ext hv]
    · obtain ⟨u, he, hu⟩ := (descends_iff.mp (hr v v.isLt)).resolve_left hv
      have hun : u < n := he.elim (fun he => (h _ he).2) fun he => (h _ he).1
      refine (ih _ hu ⟨u, hun⟩ rfl).trans (SimpleGraph.Adj.reachable ?_)
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun huv => hu.ne (congrArg (fun w : Fin n => r.getD w 0) huv), he.symm⟩

/-- If the graph of `es` on `n` vertices is connected, then there are `n` ranks below `n`, the
distances from the vertex `0`, with which every vertex passes `descends`. -/
private theorem exists_ranks {n : ℕ} {es : List (ℕ × ℕ)} (hc : (edgeGraph n es).Connected) :
    ∃ r : List ℕ, r.length = n ∧ (∀ d ∈ r, d < n) ∧ ∀ v < n, descends es r v = true := by
  obtain ⟨o⟩ := hc.nonempty
  have hn : 0 < n := o.pos
  refine ⟨List.ofFn fun v => (edgeGraph n es).dist ⟨0, hn⟩ v, by simp, ?_, fun v hv => ?_⟩
  · rw [List.forall_mem_ofFn_iff]
    intro v
    obtain ⟨w, hw, hl⟩ := hc.exists_path_of_dist ⟨0, hn⟩ v
    simpa [← hl] using hw.length_lt
  · refine descends_iff.mpr (or_iff_not_imp_left.mpr fun h0 => ?_)
    obtain ⟨u, ha, hd⟩ := SimpleGraph.exists_parent hc (s := ⟨0, hn⟩) (v := ⟨v, hv⟩)
      fun h => h0 (congrArg Fin.val h)
    rw [edgeGraph, SimpleGraph.fromRel_adj] at ha
    refine ⟨u, ha.2, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, u.isLt, hv, dite_true,
      Option.getD_some, Fin.eta]
    omega

/-! ### The verifier -/

/-- The total weight of the entries of `xs` with one end at a position at most `j` in `p` and the
other end at a position greater than `j`. -/
private def cut (p : List ℕ) (xs : List Edge) (j : ℕ) : ℕ :=
  ((xs.filter fun e => (p.idxOf e.1.1 ≤ j ∧ j < p.idxOf e.1.2) ∨
    (p.idxOf e.1.2 ≤ j ∧ j < p.idxOf e.1.1)).map Prod.snd).sum

/-- The test of an order `p` and ranks `r` for the instance `(n, xs, K)`. -/
private def check (z : MinimumCutLinearArrangementWeightedTreesInstance × List ℕ × List ℕ) :
    Bool :=
  (decide (z.1.1 = z.1.2.1.length + 1) && decide (z.2.1.length = z.1.1) && decide (0 < z.1.2.2) &&
    decide ((z.1.2.1.map Prod.fst).dedup = z.1.2.1.map Prod.fst)) &&
  (z.1.2.1.all fun e => decide (e.1.1 < z.1.1) && decide (e.1.2 < z.1.1) &&
    !decide (e.1.1 = e.1.2) && !decide ((e.1.2, e.1.1) ∈ z.1.2.1.map Prod.fst) &&
    decide (0 < e.2)) &&
  ((List.range z.2.1.length).all fun v => decide (v ∈ z.2.1) &&
    descends (z.1.2.1.map Prod.fst) z.2.2 v) &&
  (List.range z.1.2.1.length).all fun j => decide (cut z.2.1 z.1.2.1 j ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check descends cut
  simp only [Bool.decide_or]
  fun_prop

/-- The verifier accepts exactly when `n` is one more than the length of `xs`, `p` is a permutation
of the vertices, every vertex passes `descends` with the ranks `r`, the cut of `p` after each
position `j` with `j + 1 < n` has weight at most `K`, the edge list is simple with endpoints below
`n`, and the weights and `K` are positive. -/
private theorem check_iff {n K : ℕ} {xs : List Edge} {p r : List ℕ} :
    check ((n, xs, K), p, r) = true ↔ n = xs.length + 1 ∧ p.Perm (List.range n) ∧
      (∀ v < n, descends (xs.map Prod.fst) r v = true) ∧ (∀ j, j + 1 < n → cut p xs j ≤ K) ∧
      ((xs.map Prod.fst).Nodup ∧ ∀ e ∈ xs.map Prod.fst,
        e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ xs.map Prod.fst) ∧
      (∀ e ∈ xs, 0 < e.2) ∧ 0 < K := by
  have hp : p.Perm (List.range n) ↔ p.length = n ∧ ∀ v < n, v ∈ p := by
    refine ⟨fun h => ⟨by simpa using h.length_eq, fun v hv =>
      h.mem_iff.mpr (List.mem_range.mpr hv)⟩, fun ⟨hl, h⟩ => ?_⟩
    exact ((List.subperm_of_subset List.nodup_range fun v hv =>
      h v (List.mem_range.mp hv)).perm_of_length_le (by simp [hl])).symm
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, List.forall_mem_map, hp]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨rfl, hl⟩, hK⟩, hnd⟩, he⟩, hv⟩, hc⟩
    rw [hl] at hv
    exact ⟨rfl, ⟨hl, fun v h => (hv v h).1⟩, fun v h => (hv v h).2,
      fun j hj => hc j (by omega), ⟨hnd, fun e h => ⟨(he e h).1.1.1.1, (he e h).1.1.1.2,
        (he e h).1.1.2, (he e h).1.2⟩⟩, fun e h => (he e h).2, hK⟩
  · rintro ⟨rfl, ⟨hl, hm⟩, hv, hc, ⟨hnd, he⟩, hw, hK⟩
    rw [hl]
    exact ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hK⟩, hnd⟩, fun e h => ⟨⟨⟨⟨(he e h).1, (he e h).2.1⟩,
      (he e h).2.2.1⟩, (he e h).2.2.2⟩, hw e h⟩⟩, fun v h => ⟨hm v h, hv v h⟩⟩,
      fun j hj => hc j (by omega)⟩

/-! ### Membership in NP -/

/-- An instance with an accepted certificate is well-formed and feasible. -/
private theorem check_sound (i : MinimumCutLinearArrangementWeightedTreesInstance)
    (c : List ℕ × List ℕ) (h : check (i, c) = true) :
    WellFormed i ∧ MinimumCutLinearArrangementWeightedTreesFeasible i := by
  obtain ⟨hn, hp, hr, hc, hs, hw, hK⟩ := check_iff.mp h
  refine ⟨⟨hs, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected_of_descends (by omega)
    (fun e he => ⟨(hs.2 e he).1, (hs.2 e he).2.1⟩) hr, ?_⟩, hw, hK⟩, c.1, hp, hc⟩
  rw [Graph, edgeCount hs.1 hs.2, List.length_map, Nat.card_fin, hn]

/-- A well-formed feasible instance with an encoding of length `L` has an accepted certificate of
encoded length at most `3 (L + 1) (2 (L + 1) + 1) + 1`. -/
private theorem check_complete (i : MinimumCutLinearArrangementWeightedTreesInstance)
    (h : WellFormed i ∧ MinimumCutLinearArrangementWeightedTreesFeasible i) :
    ∃ c : List ℕ × List ℕ, check (i, c) = true ∧ (bitEncode c).length ≤
      3 * ((bitEncode i).length + 1) * (2 * ((bitEncode i).length + 1) + 1) + 1 := by
  obtain ⟨n, xs, K⟩ := i
  obtain ⟨⟨hs, ht, hw, hK⟩, p, hp, hc⟩ := h
  obtain ⟨hconn, hcard⟩ := SimpleGraph.isTree_iff_connected_and_card.mp ht
  rw [Graph, edgeCount hs.1 hs.2, List.length_map, Nat.card_fin] at hcard
  obtain ⟨r, hrl, hrb, hr⟩ := exists_ranks hconn
  refine ⟨(p, r), check_iff.mpr ⟨hcard.symm, hp, hr, hc, hs, hw, hK⟩, ?_⟩
  set m := (bitEncode ((n, xs, K) : MinimumCutLinearArrangementWeightedTreesInstance)).length + 1
    with hm
  have hnm : n ≤ m := by
    have := PolyRaw.length_le_encode_list xs
    simp only [PolyRaw.length_encode_prod] at hm
    dsimp only at hcard
    omega
  have hb (l : List ℕ) (hl : l.length = n) (h : ∀ v ∈ l, v < n) :
      (bitEncode l).length ≤ m * (2 * m + 1) := by
    refine (PolyRaw.length_encode_list_le l m fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (hl.le.trans hnm))
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (((h v hv).trans_le hnm).trans Nat.lt_two_pow_self)
  have hpb := hb p (by simpa using hp.length_eq) fun v hv => List.mem_range.mp (hp.mem_iff.mp hv)
  have hrb := hb r hrl hrb
  rw [PolyRaw.length_encode_prod, Nat.mul_assoc]
  dsimp only
  omega

/-- **MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementWeightedTrees_mem_NP :
    minimumCutLinearArrangementWeightedTreesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod (polyCanonical_prod cn cn) cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_prod dn dn) dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check check_sound
    (3 * (Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1) + 1)
    fun i hi => by simpa using check_complete i hi
  unfold minimumCutLinearArrangementWeightedTreesDec
  cases bitDecode (α := MinimumCutLinearArrangementWeightedTreesInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
