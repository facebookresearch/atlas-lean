/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetHardness
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to MAXIMUM LEAF SPANNING TREE

This module proves `satDec_polyManyOneRed_maximumLeafSpanningTree`: SAT reduces to MAXIMUM LEAF
SPANNING TREE.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible
  connectedDominatingSetDec)

variable {n : ℕ}

/-! ### Leaves of an edge list -/

-- A vertex incident with exactly one entry of the edge list `T`.
private def IsLeaf (T : List (ℕ × ℕ)) (v : Fin n) : Prop :=
  ∃! e ∈ T, e.1 = (v : ℕ) ∨ e.2 = (v : ℕ)

-- A leaf has at most one neighbour.
private theorem eq_of_adj_of_adj {T : List (ℕ × ℕ)} {v u w : Fin n} (hv : IsLeaf T v)
    (hu : (edgeGraph n T).Adj v u) (hw : (edgeGraph n T).Adj v w) : u = w := by
  obtain ⟨e, -, he⟩ := hv
  have key : ∀ x : Fin n, (edgeGraph n T).Adj v x →
      ((v : ℕ), (x : ℕ)) = e ∨ ((x : ℕ), (v : ℕ)) = e := by
    intro x hx
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hx
    · exact Or.inl (he _ ⟨h, Or.inl rfl⟩)
    · exact Or.inr (he _ ⟨h, Or.inr rfl⟩)
  have hvu : (v : ℕ) ≠ u := fun h => hu.ne (Fin.ext h)
  have hvw : (v : ℕ) ≠ w := fun h => hw.ne (Fin.ext h)
  apply Fin.ext
  rcases key u hu with h₁ | h₁ <;> rcases key w hw with h₂ | h₂ <;>
    rw [← h₂, Prod.mk.injEq] at h₁ <;> omega

-- On at least three vertices, two leaves of a connected edge list are not adjacent.
private theorem not_adj_of_isLeaf {T : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hT : (edgeGraph n T).Preconnected) {u v : Fin n} (hu : IsLeaf T u) (hv : IsLeaf T v)
    (huv : (edgeGraph n T).Adj u v) : False := by
  have closed : ∀ {a b : Fin n} (p : (edgeGraph n T).Walk a b), (a = u ∨ a = v) →
      (b = u ∨ b = v) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (eq_of_adj_of_adj hu h huv))
      · exact ih (Or.inl (eq_of_adj_of_adj hv h huv.symm))
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
    by_contra! h
    have key : ∀ i (hi : i < n), i ≠ (u : ℕ) → i = (v : ℕ) := fun i hi hiu =>
      congrArg Fin.val (h ⟨i, hi⟩ (fun e => hiu (congrArg Fin.val e)))
    have := key 0 (by omega)
    have := key 1 (by omega)
    have := key 2 (by omega)
    omega
  obtain ⟨p⟩ := hT u w
  rcases closed p (Or.inl rfl) with h | h
  · exact hwu h
  · exact hwv h

/-! ### From a spanning tree to a connected dominating set -/

-- Walking in the tree towards a vertex of `S`, the steps through leaves outside `S` can be cut.
private theorem reachable_of_walk {T : List (ℕ × ℕ)} {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hT : (edgeGraph n T).Preconnected) (hTG : edgeGraph n T ≤ G) {S : Finset (Fin n)}
    (hS : ∀ v, v ∉ S → IsLeaf T v) {a b : Fin n} (p : (edgeGraph n T).Walk a b) (hb : b ∈ S) :
    ∃ a' : Fin n, ∃ ha' : a' ∈ S, (a' = a ∨ (a ∉ S ∧ (edgeGraph n T).Adj a a')) ∧
      (G.induce (S : Set (Fin n))).Reachable ⟨a', ha'⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨_, hb, Or.inl rfl, SimpleGraph.Reachable.refl _⟩
  | @cons a z b h q ih =>
    obtain ⟨z', hz', hzz', hr⟩ := ih hb
    by_cases ha : a ∈ S
    · refine ⟨a, ha, Or.inl rfl, ?_⟩
      rcases hzz' with rfl | ⟨hz, hzz'⟩
      · exact (SimpleGraph.Adj.reachable
          (show (G.induce (S : Set (Fin n))).Adj ⟨a, ha⟩ ⟨z', hz'⟩ from hTG h)).trans hr
      · obtain rfl := eq_of_adj_of_adj (hS z hz) h.symm hzz'
        exact hr
    · have hz : z ∈ S := by
        by_contra hz
        exact not_adj_of_isLeaf hn hT (hS a ha) (hS z hz) h
      refine ⟨z, hz, Or.inr ⟨ha, h⟩, ?_⟩
      rcases hzz' with rfl | ⟨hz'', -⟩
      · exact hr
      · exact absurd hz hz''

private theorem induce_connected {T : List (ℕ × ℕ)} {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hT : (edgeGraph n T).Connected) (hTG : edgeGraph n T ≤ G) {S : Finset (Fin n)}
    (hS : ∀ v, v ∉ S → IsLeaf T v) : (G.induce (S : Set (Fin n))).Connected := by
  obtain ⟨s, hs⟩ : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨u, hu⟩ := hT.preconnected.exists_adj_of_nontrivial ⟨0, by omega⟩
    exact not_adj_of_isLeaf hn hT.preconnected (hS _ (by simp [h])) (hS _ (by simp [h])) hu
  have : Nonempty (S : Set (Fin n)) := ⟨⟨s, hs⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := hT.preconnected x.1 y.1
  obtain ⟨a', ha', h, hr⟩ := reachable_of_walk hn hT.preconnected hTG hS p y.2
  rcases h with rfl | ⟨hx, -⟩
  · exact hr
  · exact absurd x.2 hx

private theorem cds_of_mlst {k : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : MaximumLeafSpanningTreeFeasible (n, es, n - k)) :
    ConnectedDominatingSetFeasible (n, es, k) := by
  obtain ⟨T, hsub, -, -, hT, L, hL, hleaf⟩ := h
  have hTG : edgeGraph n T ≤ edgeGraph n es := fun _ _ hab => by
    obtain ⟨hne, h'⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, h'.imp (hsub.subset ·) (hsub.subset ·)⟩
  change ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) ∧
    ((edgeGraph n es).induce (S : Set (Fin n))).Connected
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · refine ⟨{⟨0, hn⟩}, by simpa using hk, fun v => ?_, ?_⟩
    · by_cases hv : v = ⟨0, hn⟩
      · exact Or.inl (by simp [hv])
      · refine Or.inr ⟨⟨0, hn⟩, by simp, ?_⟩
        have h₀ : (v : ℕ) ≠ 0 := fun e => hv (Fin.ext e)
        have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
        obtain ⟨u, hu⟩ := hT.preconnected.exists_adj_of_nontrivial ⟨0, hn⟩
        have huv : u = v := by
          have h₁ : (u : ℕ) ≠ 0 := fun e => hu.ne (Fin.ext e.symm)
          exact Fin.ext (by omega)
        exact hTG (huv ▸ hu)
    · have : Nonempty (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨⟨0, hn⟩, by simp⟩⟩
      refine ⟨fun x y => ?_⟩
      have hx := x.2
      have hy := y.2
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
      exact SimpleGraph.Reachable.refl _
  · refine ⟨Lᶜ, ?_, fun v => ?_,
      induce_connected hn3 hT hTG fun v hv => hleaf v (by simpa using hv)⟩
    · have := L.card_le_univ
      have hL' : n - k ≤ L.card := hL
      rw [Fintype.card_fin] at this
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · by_cases hv : v ∈ L
      · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
        obtain ⟨u, hu⟩ := hT.preconnected.exists_adj_of_nontrivial v
        refine Or.inr ⟨u, ?_, hTG hu.symm⟩
        rw [Finset.mem_compl]
        exact fun huL => not_adj_of_isLeaf hn3 hT.preconnected (hleaf v hv) (hleaf u huL) hu
      · exact Or.inl (by simpa using hv)

/-! ### From a connected dominating set to a spanning tree -/

private theorem mlst_of_cds {k : ℕ} {es : List (ℕ × ℕ)} (hn : 1 ≤ n) (hnd : es.Nodup)
    (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (h : ConnectedDominatingSetFeasible (n, es, k)) :
    MaximumLeafSpanningTreeFeasible (n, es, n - k) := by
  classical
  change ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) ∧
    ((edgeGraph n es).induce (S : Set (Fin n))).Connected at h
  obtain ⟨S, hSk, hdom, hconn⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpar : ∀ v, v ∉ S → ∃ u ∈ S, (edgeGraph n es).Adj u v := fun v hv =>
    (hdom v).resolve_left hv
  choose! par hparS hparG using hpar
  -- Keep the edges inside `S` and one edge from each vertex outside `S` to `S`.
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => (edgeGraph n es).Adj a b ∧
        ((a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b = par a) ∨ (b ∉ S ∧ a = par b))
      symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by tauto⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ => h.ne rfl⟩ }
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∈ S := by
    obtain ⟨⟨s, hs⟩⟩ := hconn.nonempty
    exact ⟨s, hs⟩
  have hreachS : ∀ x ∈ S, G'.Reachable s₀ x := by
    intro x hx
    obtain ⟨p⟩ := hconn.preconnected ⟨s₀, hs₀⟩ ⟨x, hx⟩
    let φ : (edgeGraph n es).induce (S : Set (Fin n)) →g G' :=
      ⟨Subtype.val, fun {a b} hab => ⟨hab, Or.inl ⟨a.2, b.2⟩⟩⟩
    exact ⟨p.map φ⟩
  have hreach : ∀ x, G'.Reachable s₀ x := by
    intro x
    by_cases hx : x ∈ S
    · exact hreachS x hx
    · exact (hreachS _ (hparS x hx)).trans
        (SimpleGraph.Adj.reachable ⟨hparG x hx, Or.inr (Or.inr ⟨hx, rfl⟩)⟩)
  have hG' : G'.Connected := ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  obtain ⟨T, hTG', hT⟩ := hG'.exists_isTree_le
  have hTG : ∀ {a b}, T.Adj a b → (edgeGraph n es).Adj a b := fun h => (hTG' h).1
  have hTpar : ∀ {v w}, v ∉ S → T.Adj v w → w = par v := by
    intro v w hv h
    rcases (hTG' h).2 with ⟨h₁, -⟩ | ⟨-, h₂⟩ | ⟨hw, h₃⟩
    · exact absurd h₁ hv
    · exact h₂
    · exact absurd (h₃ ▸ hparS w hw) hv
  -- The tree as a sublist of the edge list.
  let P : ℕ × ℕ → Prop := fun e => ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), T.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩
  let Tl := es.filter fun e => decide (P e)
  have hmem : ∀ e, e ∈ Tl ↔ e ∈ es ∧ P e := fun e => by
    simp only [Tl, List.mem_filter, decide_eq_true_eq]
  have hgraph : edgeGraph n Tl = T := by
    ext a b
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · obtain ⟨-, _, _, h⟩ := (hmem _).1 h
        exact h
      · obtain ⟨-, _, _, h⟩ := (hmem _).1 h
        exact h.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      obtain ⟨-, h' | h'⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (hTG h)
      · exact Or.inl ((hmem _).2 ⟨h', a.isLt, b.isLt, h⟩)
      · exact Or.inr ((hmem _).2 ⟨h', b.isLt, a.isLt, h.symm⟩)
  have hlen : Tl.length = n - 1 := by
    have hcard := hT.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    let f : ℕ × ℕ → Sym2 (Fin n) := fun e =>
      if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, hn⟩, ⟨0, hn⟩)
    have hf : ∀ e (h₁ : e.1 < n) (h₂ : e.2 < n), f e = s(⟨e.1, h₁⟩, ⟨e.2, h₂⟩) :=
      fun e h₁ h₂ => by simp [f, h₁, h₂]
    have hnodup : (Tl.map f).Nodup := by
      refine (hnd.filter _).map_on fun x hx y hy hxy => ?_
      obtain ⟨hx, -⟩ := (hmem x).1 hx
      obtain ⟨hy, -⟩ := (hmem y).1 hy
      obtain ⟨hx₁, hx₂, -, hxr⟩ := hwf x hx
      obtain ⟨hy₁, hy₂, -, -⟩ := hwf y hy
      rw [hf x hx₁ hx₂, hf y hy₁ hy₂, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
      · have : (x.2, x.1) = y := Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
        exact absurd (this ▸ hy) hxr
    have himage : (Tl.map f).toFinset = T.edgeFinset := by
      ext s
      simp only [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨-, h₁, h₂, h⟩ := (hmem e).1 he
        rw [hf e h₁ h₂]
        exact h
      · induction s using Sym2.ind with
        | h a b =>
          intro hab
          rw [SimpleGraph.mem_edgeSet] at hab
          obtain ⟨-, h' | h'⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (hTG hab)
          · exact ⟨_, (hmem _).2 ⟨h', a.isLt, b.isLt, hab⟩, hf _ a.isLt b.isLt⟩
          · exact ⟨_, (hmem _).2 ⟨h', b.isLt, a.isLt, hab.symm⟩,
              (hf _ b.isLt a.isLt).trans Sym2.eq_swap⟩
    rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup hnodup, himage]
    omega
  refine ⟨Tl, List.filter_sublist, hnd.filter _, hlen, hgraph ▸ hT.connected, Sᶜ, ?_, ?_⟩
  · change n - k ≤ (Sᶜ).card
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro v hv
    rw [Finset.mem_compl] at hv
    have : Nontrivial (Fin n) := nontrivial_of_ne v s₀ fun h => hv (h ▸ hs₀)
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    have hinc : ∀ e ∈ Tl, (e.1 = (v : ℕ) ∨ e.2 = (v : ℕ)) →
        e = ((v : ℕ), (par v : ℕ)) ∨ e = ((par v : ℕ), (v : ℕ)) := by
      intro e he hev
      obtain ⟨-, h₁, h₂, h⟩ := (hmem e).1 he
      rcases hev with hev | hev
      · left
        have hv' : (⟨e.1, h₁⟩ : Fin n) = v := Fin.ext hev
        rw [hv'] at h
        exact Prod.ext hev (congrArg Fin.val (hTpar hv h))
      · right
        have hv' : (⟨e.2, h₂⟩ : Fin n) = v := Fin.ext hev
        rw [hv'] at h
        exact Prod.ext (congrArg Fin.val (hTpar hv h.symm)) hev
    have hnot : ¬ (((v : ℕ), (par v : ℕ)) ∈ es ∧ ((par v : ℕ), (v : ℕ)) ∈ es) :=
      fun ⟨h₁, h₂⟩ => (hwf _ h₁).2.2.2 h₂
    obtain ⟨e₀, he₀, he₀v⟩ : ∃ e ∈ Tl, e.1 = (v : ℕ) ∨ e.2 = (v : ℕ) := by
      have hw' : (edgeGraph n Tl).Adj v w := by rw [hgraph]; exact hw
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hw'
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    refine ⟨e₀, ⟨he₀, he₀v⟩, fun e ⟨he, hev⟩ => ?_⟩
    have hes := ((hmem e).1 he).1
    have he₀s := ((hmem e₀).1 he₀).1
    rcases hinc e he hev with rfl | rfl <;> rcases hinc e₀ he₀ he₀v with rfl | rfl
    · rfl
    · exact absurd ⟨hes, he₀s⟩ hnot
    · exact absurd ⟨he₀s, hes⟩ hnot
    · rfl

/-! ### The reduction from CONNECTED DOMINATING SET -/

private theorem not_feasible_of_eq_zero {i : ConnectedDominatingSetInstance}
    (h : i.1 = 0 ∨ i.2.2 = 0) : ¬ ConnectedDominatingSetFeasible i := by
  rintro ⟨S, hS, -, hc⟩
  obtain ⟨⟨s, hs⟩⟩ := hc.nonempty
  rcases h with h | h
  · have := s.isLt
    omega
  · have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [this] at hs

-- For `k ≥ 1`, a graph on `n ≥ 1` vertices has a connected dominating set of at most `k`
-- vertices exactly when it has a spanning tree with at least `n - k` leaves (`cds_of_mlst` and
-- `mlst_of_cds`). So the bound `k ≥ 1` becomes `n - k`; the bound `0` gives a malformed instance.
private def toLeafInstance (i : ConnectedDominatingSetInstance) :
    MaximumLeafSpanningTreeInstance :=
  if i.2.2 = 0 then (0, [], 0) else (i.1, i.2.1, i.1 - i.2.2)

private theorem connectedDominatingSetDec_eq (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetDec (bitEncode i) =
      maximumLeafSpanningTreeDec (bitEncode (toLeafInstance i)) := by
  obtain ⟨n, es, k⟩ := i
  simp only [connectedDominatingSetDec, maximumLeafSpanningTreeDec, bitDecode_bitEncode]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold toLeafInstance
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    exact iff_of_false (fun h => not_feasible_of_eq_zero (Or.inr rfl) h.2)
      (fun h => absurd h.1.1 (lt_irrefl 0))
  · simp only [hk, ↓reduceIte]
    by_cases hn : n = 0
    · exact iff_of_false (fun h => not_feasible_of_eq_zero (Or.inl hn) h.2)
        (fun h => absurd h.1.1 (by simp [hn]))
    · change (es.Nodup ∧ _) ∧ _ ↔ (0 < n ∧ es.Nodup ∧ _) ∧ _
      constructor
      · rintro ⟨⟨hnd, hwf⟩, h⟩
        exact ⟨⟨Nat.pos_of_ne_zero hn, hnd, hwf⟩, mlst_of_cds (Nat.pos_of_ne_zero hn) hnd hwf h⟩
      · rintro ⟨⟨-, hnd, hwf⟩, h⟩
        exact ⟨⟨hnd, hwf⟩, cds_of_mlst (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hn) h⟩

-- The reduction from CONNECTED DOMINATING SET on bit strings. Placed after the reductions from
-- SAT to VERTEX COVER and from VERTEX COVER to CONNECTED DOMINATING SET, it gives the reduction
-- from SAT to MAXIMUM LEAF SPANNING TREE.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ConnectedDominatingSetInstance) x).elim (0, [], 0) toLeafInstance)

private theorem reduce_correct (x : List Bool) :
    connectedDominatingSetDec x = maximumLeafSpanningTreeDec (reduce x) := by
  unfold reduce
  cases hx : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none =>
    have h₁ : connectedDominatingSetDec x = false := by simp [connectedDominatingSetDec, hx]
    rw [h₁, Option.elim_none]
    symm
    simp [maximumLeafSpanningTreeDec, WellFormed]
  | some i =>
    rw [Option.elim_some, ← connectedDominatingSetDec_eq]
    simp [connectedDominatingSetDec, hx]

private theorem polyRaw_toLeafInstance : PolyRaw toLeafInstance := by
  have hk : PolyRaw fun i : ConnectedDominatingSetInstance => decide (i.2.2 = 0) :=
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const 0)).comp PolyRaw.natEq
  have hsub : PolyRaw fun i : ConnectedDominatingSetInstance => i.1 - i.2.2 :=
    (PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd)).comp
      (BinaryNatArith.natSub_raw : PolyRaw fun p : ℕ × ℕ => p.1 - p.2)
  refine (PolyRaw.ite hk (PolyRaw.const ((0, [], 0) : MaximumLeafSpanningTreeInstance))
    (PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst) hsub))).congr
      fun i => ?_
  by_cases h : i.2.2 = 0 <;> simp [toLeafInstance, h]

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical ConnectedDominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd polyRaw_toLeafInstance (0, [], 0)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to MAXIMUM LEAF SPANNING TREE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM LEAF SPANNING TREE. -/
public theorem satDec_polyManyOneRed_maximumLeafSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLeafSpanningTreeDec :=
  satDec_polyManyOneRed_cliqueDec.trans <| cliqueDec_polyManyOneRed_indSetDec.trans <|
    indSetDec_polyManyOneRed_vertexCoverDec.trans <|
      ConnectedDominatingSet.vertexCoverDec_polyManyOneRed_connectedDominatingSet.trans
        ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
