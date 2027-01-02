/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KSpanningTreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to K-SPANNING TREE

From a vertex-cover instance, join a root to every candidate vertex and join each edge terminal
to its two candidates. Give the root and every terminal a zero-weight pendant edge. The vertex
threshold and weight budget together force all pendant edges into any feasible tree and bound
the number of candidate vertices. The reduction writes this graph in the canonical binary encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KSpanningTree

open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints Graph weight)
open SimpleGraph
open Cslib.Complexity.Karp
open scoped BigOperators

private def stems (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).map fun u => (u, n, 2)

private def pendants (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (m + 1)).map fun j => (n + j, n + m + 1 + j, 0)

private def links (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range es.length).flatMap fun j =>
    let e := es[j]?.getD (0, 0)
    [(e.1, n + 1 + j, 2), (e.2, n + 1 + j, 2)]

private abbrev instanceOf (n k : ℕ) (es : List (ℕ × ℕ)) : BoundedDiameterSpanningTreeInstance :=
  (n + 2 * es.length + 2, (stems n ++ pendants n es.length) ++ links n es,
    k + 2 * es.length + 2, 2 * (k + es.length) + 1)

private def Valid (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private theorem mem_stems {n u v w : ℕ} :
    (u, v, w) ∈ stems n ↔ u < n ∧ v = n ∧ w = 2 := by
  simp [stems, eq_comm, and_left_comm]

private theorem mem_pendants {n m u v w : ℕ} :
    (u, v, w) ∈ pendants n m ↔
      ∃ j < m + 1, u = n + j ∧ v = n + m + 1 + j ∧ w = 0 := by
  simp only [pendants, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact exists_congr fun j => by
    simp only [eq_comm]

private theorem mem_links {n u v w : ℕ} {es : List (ℕ × ℕ)} :
    (u, v, w) ∈ links n es ↔ ∃ j : Fin es.length,
      (u = es[j].1 ∨ u = es[j].2) ∧ v = n + 1 + j ∧ w = 2 := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp h
    have hj := List.mem_range.mp hj
    refine ⟨⟨j, hj⟩, ?_⟩
    simp only [List.getElem?_eq_getElem hj, Option.getD_some, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨ha, hv, hw⟩ | ⟨hb, hv, hw⟩
    · exact ⟨Or.inl ha, hv, hw⟩
    · exact ⟨Or.inr hb, hv, hw⟩
  · rintro ⟨j, h, rfl, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr j.isLt, ?_⟩
    rw [List.getElem?_eq_getElem j.isLt]
    rcases h with h | h <;> simp [h]

private theorem edge_order {n k u v w : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    (h : (u, v, w) ∈ (instanceOf n k es).2.1) :
    u < v ∧ v < n + 2 * es.length + 2 := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨h, rfl, _⟩ := mem_stems.mp h
    omega
  · obtain ⟨j, hj, rfl, rfl, _⟩ := mem_pendants.mp h
    omega
  · obtain ⟨j, hj, rfl, _⟩ := mem_links.mp h
    obtain ⟨hab, hbn⟩ := he es[j] (List.getElem_mem j.isLt)
    have := j.isLt
    rcases hj with h | h <;> omega

private theorem edge_kind {n k u v w : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    (h : (u, v, w) ∈ (instanceOf n k es).2.1) :
    (n ≤ u ∧ u ≤ n + es.length ∧ v = u + es.length + 1 ∧ w = 0) ∨
      (u < n ∧ n ≤ v ∧ v ≤ n + es.length ∧ w = 2) := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨h, rfl, rfl⟩ := mem_stems.mp h
    omega
  · obtain ⟨j, hj, rfl, rfl, rfl⟩ := mem_pendants.mp h
    omega
  · obtain ⟨j, hj, rfl, rfl⟩ := mem_links.mp h
    obtain ⟨hab, hbn⟩ := he es[j] (List.getElem_mem j.isLt)
    have := j.isLt
    rcases hj with h | h <;> omega

private theorem wellFormed_iff {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es) :
    WellFormed (instanceOf n k es) ↔ k ≤ n := by
  change ((_ ∧ _) ∧ _ ∧ k + 2 * es.length + 2 ≤ n + 2 * es.length + 2 ∧ _) ↔ _
  refine ⟨fun h => by have := h.2.2.1; omega, fun hk => ?_⟩
  refine ⟨⟨?_, ?_⟩, by dsimp [instanceOf]; omega, by omega, by dsimp [instanceOf]; omega⟩
  · simp only [endpoints, List.map_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [stems, List.map_map]
      exact List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    · rw [pendants, List.map_map]
      exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel (congrArg Prod.fst h))
    · intro a ha b hb eq
      obtain ⟨⟨u, v, w⟩, hs, hs'⟩ := List.mem_map.mp ha
      obtain ⟨⟨x, y, z⟩, hp, hp'⟩ := List.mem_map.mp hb
      have hh : v = y := congrArg Prod.snd (hs'.trans (eq.trans hp'.symm))
      obtain ⟨j, hj, _, hy, _⟩ := mem_pendants.mp hp
      have hv := (mem_stems.mp hs).2.1
      omega
    · rw [links, List.map_flatMap, List.nodup_flatMap]
      constructor
      · intro j hj
        have h := List.mem_range.mp hj
        have hj' := (he _ (List.getElem_mem h)).1.ne
        simp [List.getElem?_eq_getElem h, hj']
      · have hnd : (List.range es.length).Nodup := List.nodup_range
        apply hnd.imp
        intro i j hij
        apply List.disjoint_left.mpr
        intro e hi hj
        have hs (r : ℕ) (hr : e ∈
            [(es[r]?.getD (0, 0)).1, (es[r]?.getD (0, 0)).2].map (fun a => (a, n + 1 + r))) :
            e.2 = n + 1 + r := by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          rfl
        exact hij (by have := hs i hi; have := hs j hj; omega)
    · intro a ha b hb eq
      rw [List.mem_append] at ha
      obtain ⟨⟨u, v, w⟩, hlink, hl'⟩ := List.mem_map.mp hb
      obtain ⟨j, _, hv, _⟩ := mem_links.mp hlink
      rcases ha with ha | ha
      · obtain ⟨⟨x, y, z⟩, hstem, hs'⟩ := List.mem_map.mp ha
        have hh : y = v := congrArg Prod.snd (hs'.trans (eq.trans hl'.symm))
        have hy := (mem_stems.mp hstem).2.1
        omega
      · obtain ⟨⟨x, y, z⟩, hpendant, hp'⟩ := List.mem_map.mp ha
        have hh : y = v := congrArg Prod.snd (hp'.trans (eq.trans hl'.symm))
        obtain ⟨i, hi, _, hy, _⟩ := mem_pendants.mp hpendant
        have := j.isLt
        omega
  · rintro ⟨u, v⟩ hv
    obtain ⟨⟨a, b, w⟩, hw, h⟩ := List.mem_map.mp hv
    change (a, b) = (u, v) at h
    cases h
    obtain ⟨hlt, hb⟩ := edge_order he hw
    refine ⟨hlt.trans hb, hb, hlt.ne, ?_⟩
    intro hrev
    obtain ⟨⟨a, b, w⟩, hw, h⟩ := List.mem_map.mp hrev
    change (a, b) = (v, u) at h
    cases h
    exact hlt.not_gt (edge_order he hw).1

private theorem weight_of_edge {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    {u v : Fin (instanceOf n k es).1} {w : ℕ}
    (h : (u.val, v.val, w) ∈ (instanceOf n k es).2.1) :
    weight (instanceOf n k es) s(u, v) = w := by
  let p : ℕ × ℕ × ℕ → Bool := fun e => decide (s(u.val, v.val) = s(e.1, e.2.1))
  have someEntry : ∃ e, ((instanceOf n k es).2.1.find? p) = some e := by
    cases hf : (instanceOf n k es).2.1.find? p with
    | none =>
      have hbad := List.find?_eq_none.mp hf _ h
      simp [p] at hbad
    | some e => exact ⟨e, rfl⟩
  obtain ⟨⟨a, b, z⟩, hf⟩ := someEntry
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  have hd : u.val = a ∧ v.val = b := by
    have h₁ := (edge_order he h).1
    have h₂ := (edge_order he hm).1
    have hh : s(u.val, v.val) = s(a, b) := of_decide_eq_true hp
    rcases Sym2.eq_iff.mp hh with hh | hh
    · exact hh
    · omega
  obtain ⟨rfl, rfl⟩ := hd
  have hz := edge_kind he hm
  have hw := edge_kind he h
  have : z = w := by omega
  change (((instanceOf n k es).2.1.find? p).map fun e => e.2.2).getD 0 = w
  rw [hf]
  exact this

private abbrev Vertex (n : ℕ) (es : List (ℕ × ℕ)) := Fin (n + 2 * es.length + 2)

private def candidate {n : ℕ} {es : List (ℕ × ℕ)} : Fin n ↪ Vertex n es where
  toFun u := ⟨u, by have := u.isLt; omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun u : Vertex n es => u.val) h)

private def auxiliary {n : ℕ} {es : List (ℕ × ℕ)} : Fin (2 * es.length + 2) ↪ Vertex n es where
  toFun j := ⟨n + j, by have := j.isLt; omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg (fun u : Vertex n es => u.val) h))

private def hub {n : ℕ} {es : List (ℕ × ℕ)} (j : Fin (es.length + 1)) : Vertex n es :=
  auxiliary ⟨j, by have := j.isLt; omega⟩

private def leaf {n : ℕ} {es : List (ℕ × ℕ)} (j : Fin (es.length + 1)) : Vertex n es :=
  auxiliary ⟨es.length + 1 + j, by have := j.isLt; omega⟩

private def pendantEdge {n : ℕ} {es : List (ℕ × ℕ)} : Fin (es.length + 1) ↪ Sym2 (Vertex n es) where
  toFun j := s(hub j, leaf j)
  inj' a b h := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h.1))
    · have hh := congrArg Fin.val h.1
      change n + a.val = n + (es.length + 1 + b.val) at hh
      have := a.isLt
      omega

private def chosen {n : ℕ} {es : List (ℕ × ℕ)} (C : Finset (Fin n)) : Finset (Vertex n es) :=
  C.map (candidate (es := es)) ∪ Finset.univ.map (auxiliary (n := n) (es := es))

private theorem mem_auxiliary {n : ℕ} {es : List (ℕ × ℕ)} {u : Vertex n es} :
    u ∈ (Finset.univ.map auxiliary : Finset (Vertex n es)) ↔ n ≤ u.val := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    change n ≤ n + j.val
    omega
  · intro h
    have := u.isLt
    exact ⟨⟨u.val - n, by omega⟩, Fin.ext (by change n + (u.val - n) = u.val; omega)⟩

private theorem card_chosen {n : ℕ} {es : List (ℕ × ℕ)} (C : Finset (Fin n)) :
    (chosen (es := es) C).card = C.card + 2 * es.length + 2 := by
  rw [chosen, Finset.card_union_of_disjoint]
  · simp [Nat.add_assoc]
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu
    exact (Nat.not_le_of_lt v.isLt) (mem_auxiliary.mp hv)

private theorem adj_of_entry {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    {u v : Vertex n es} {w : ℕ}
    (h : (u.val, v.val, w) ∈ (instanceOf n k es).2.1) :
    (Graph (instanceOf n k es)).Adj u v :=
  ⟨fun h' => (edge_order he h).1.ne (congrArg Fin.val h'), Or.inl
    (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

private theorem entry_of_adj {n k : ℕ} {es : List (ℕ × ℕ)} {u v : Vertex n es}
    (h : (Graph (instanceOf n k es)).Adj u v) :
    (∃ w, (u.val, v.val, w) ∈ (instanceOf n k es).2.1) ∨
    (∃ w, (v.val, u.val, w) ∈ (instanceOf n k es).2.1) := by
  rcases h.2 with h | h
  · obtain ⟨⟨a, b, w⟩, hw, hab⟩ := List.mem_map.mp h
    cases hab
    exact Or.inl ⟨_, hw⟩
  · obtain ⟨⟨a, b, w⟩, hw, hab⟩ := List.mem_map.mp h
    cases hab
    exact Or.inr ⟨_, hw⟩

private theorem pendant_mem (n k : ℕ) (es : List (ℕ × ℕ)) (j : Fin (es.length + 1)) :
    ((hub (n := n) (es := es) j).val, (leaf (n := n) (es := es) j).val, 0) ∈
      (instanceOf n k es).2.1 := by
  apply List.mem_append_left
  apply List.mem_append_right
  refine mem_pendants.mpr ⟨j, j.isLt, rfl, ?_, rfl⟩
  change n + (es.length + 1 + j.val) = n + es.length + 1 + j.val
  omega

private theorem leaf_neighbor {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    {j : Fin (es.length + 1)} {v : Vertex n es}
    (h : (Graph (instanceOf n k es)).Adj (leaf j) v) : v = hub j := by
  have hj := j.isLt
  have hl : (leaf (n := n) (es := es) j).val = n + (es.length + 1 + j) := rfl
  rcases entry_of_adj h with ⟨w, hw⟩ | ⟨w, hw⟩
  · rcases edge_kind he hw with h | h <;> omega
  · apply Fin.ext
    change v.val = n + j
    rcases edge_kind he hw with h | h <;> omega

private theorem terminal_neighbor {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    {j : Fin es.length} {v : Vertex n es}
    (h : (Graph (instanceOf n k es)).Adj (hub j.succ) v)
    (hv : v ≠ leaf j.succ) : v.val = es[j].1 ∨ v.val = es[j].2 := by
  have hj := j.isLt
  have hh : (hub (n := n) (es := es) j.succ).val = n + (j.val + 1) := rfl
  have hl : (leaf (n := n) (es := es) j.succ).val = n + (es.length + 1 + (j.val + 1)) := rfl
  rcases entry_of_adj h with ⟨w, hw⟩ | ⟨w, hw⟩
  · rcases edge_kind he hw with h | h
    · exact False.elim (hv (Fin.ext (by omega)))
    · omega
  · simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · obtain ⟨_, hv, _⟩ := mem_stems.mp hw
      omega
    · obtain ⟨a, ha, _, hv, _⟩ := mem_pendants.mp hw
      omega
    · obtain ⟨a, h, ha, _⟩ := mem_links.mp hw
      have e : a = j := Fin.ext (by omega)
      subst a
      exact h

open Classical in
private theorem weight_iff {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    {e : Sym2 (Vertex n es)} (h : e ∈ (Graph (instanceOf n k es)).edgeSet) :
    weight (instanceOf n k es) e =
      if e ∈ Set.range (pendantEdge (n := n) (es := es)) then 0 else 2 := by
  classical
  by_cases hm : e ∈ Set.range (pendantEdge (n := n) (es := es))
  · obtain ⟨j, rfl⟩ := hm
    rw [ite_eq_left ⟨j, rfl⟩]
    exact weight_of_edge he (pendant_mem n k es j)
  · rw [ite_eq_right hm]
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ha : (Graph (instanceOf n k es)).Adj u v := h
      rcases entry_of_adj ha with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [weight_of_edge he hw]
        rcases edge_kind he hw with ⟨hu, hv, hh, _⟩ | h
        · exfalso
          let j : Fin (es.length + 1) := ⟨u.val - n, by omega⟩
          refine hm ⟨j, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩)⟩
          · change n + (u.val - n) = u.val
            omega
          · change n + (es.length + 1 + (u.val - n)) = v.val
            omega
        · exact h.2.2.2
      · rw [Sym2.eq_swap, weight_of_edge he hw]
        rcases edge_kind he hw with ⟨hu, hv, hh, _⟩ | h
        · exfalso
          let j : Fin (es.length + 1) := ⟨v.val - n, by omega⟩
          refine hm ⟨j, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩)⟩
          · change n + (v.val - n) = v.val
            omega
          · change n + (es.length + 1 + (v.val - n)) = u.val
            omega
        · exact h.2.2.2

private noncomputable def paid {n k : ℕ} {es : List (ℕ × ℕ)}
    (T : (Graph (instanceOf n k es)).Subgraph) : Finset (Sym2 (Vertex n es)) :=
  open Classical in
  T.spanningCoe.edgeFinset.filter fun e => e ∉ Set.range (pendantEdge (n := n) (es := es))

private noncomputable def free {n k : ℕ} {es : List (ℕ × ℕ)}
    (T : (Graph (instanceOf n k es)).Subgraph) : Finset (Sym2 (Vertex n es)) :=
  open Classical in
  T.spanningCoe.edgeFinset.filter fun e => e ∈ Set.range (pendantEdge (n := n) (es := es))

private theorem weight_sum {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    (T : (Graph (instanceOf n k es)).Subgraph) :
    (∑ᶠ e ∈ T.edgeSet, weight (instanceOf n k es) e) = 2 * (paid T).card := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have h : (Set.toFinite T.edgeSet).toFinset = T.spanningCoe.edgeFinset := by
    ext e
    simp [Subgraph.edgeSet_spanningCoe]
  rw [h]
  calc
    _ = ∑ e ∈ T.spanningCoe.edgeFinset,
        if e ∉ Set.range (pendantEdge (n := n) (es := es)) then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e hm
      rw [weight_iff he]
      · split_ifs <;> simp_all
      · exact T.edgeSet_subset (by simpa [Subgraph.edgeSet_spanningCoe] using hm)
    _ = 2 * (paid T).card := by rw [← Finset.sum_filter]; simp [paid, Nat.mul_comm]

private theorem tree_partition {n k : ℕ} {es : List (ℕ × ℕ)}
    {T : (Graph (instanceOf n k es)).Subgraph} (ht : T.coe.IsTree) :
    (paid T).card + (free T).card + 1 = T.verts.ncard := by
  classical
  rw [Nat.add_comm (paid T).card, free, paid, Finset.card_filter_add_card_filter_not,
    SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Subgraph.edgeSet_spanningCoe,
    ← T.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]
  simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using ht.card_edgeFinset

private theorem free_subset {n k : ℕ} {es : List (ℕ × ℕ)}
    (T : (Graph (instanceOf n k es)).Subgraph) :
    free T ⊆ Finset.univ.map pendantEdge := by
  classical
  intro e h
  obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp h).2
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

private theorem all_auxiliary {n k : ℕ} {es : List (ℕ × ℕ)}
    {T : (Graph (instanceOf n k es)).Subgraph}
    (h : free T = Finset.univ.map pendantEdge) :
    ∀ u : Vertex n es, n ≤ u.val → u ∈ T.verts := by
  classical
  have adj (j : Fin (es.length + 1)) : T.Adj (hub j) (leaf j) := by
    have hm : pendantEdge j ∈ free T := by rw [h]; simp
    exact (mem_edgeFinset.mp (Finset.mem_filter.mp hm).1)
  intro u hu
  have hlt := u.isLt
  by_cases hlow : u.val ≤ n + es.length
  · let j : Fin (es.length + 1) := ⟨u.val - n, by omega⟩
    have eq : hub (n := n) (es := es) j = u := Fin.ext (by change n + (u.val - n) = u.val; omega)
    exact eq ▸ T.edge_vert (adj j)
  · let j : Fin (es.length + 1) := ⟨u.val - (n + es.length + 1), by omega⟩
    have eq : leaf (n := n) (es := es) j = u := Fin.ext (by
      change n + (es.length + 1 + (u.val - (n + es.length + 1))) = u.val
      omega)
    exact eq ▸ T.edge_vert (adj j).symm

private theorem feasible_cover {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    (hk : k ≤ n) (hf : KSpanningTreeFeasible (instanceOf n k es)) :
    ∃ C : Finset (Fin n), C.card = k ∧ (edgeGraph n es).IsVertexCover (C : Set (Fin n)) := by
  classical
  obtain ⟨T, ht, hs, hw⟩ := hf
  change k + 2 * es.length + 2 ≤ T.verts.ncard at hs
  change _ ≤ 2 * (k + es.length) + 1 at hw
  rw [weight_sum he] at hw
  have hp := tree_partition ht
  have hfree := Finset.card_le_card (free_subset T)
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hfree
  have eq : free T = Finset.univ.map pendantEdge := by
    apply Finset.eq_of_subset_of_card_le (free_subset T)
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have haux := all_auxiliary eq
  let C : Finset (Fin n) := Finset.univ.filter fun u => candidate (es := es) u ∈ T.verts
  have sub : (↑(chosen (es := es) C) : Set _) ⊆ T.verts := by
    intro u hu
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hm | hm
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hm
      exact (Finset.mem_filter.mp hv).2
    · exact haux u (mem_auxiliary.mp hm)
  have hcard := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, card_chosen] at hcard
  have hkC : C.card ≤ k := by omega
  have covers : (edgeGraph n es).IsVertexCover (C : Set (Fin n)) := by
    suffices all : ∀ a b : Fin n, (a.val, b.val) ∈ es → a ∈ C ∨ b ∈ C by
      intro a b hab
      exact hab.2.elim (all a b) (fun h => (all b a h).symm)
    intro a b hab
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hab
    let idx : Fin es.length := ⟨j, hj⟩
    let u : T.verts := ⟨hub idx.succ, haux _ (by change n ≤ n + (j + 1); omega)⟩
    let r : T.verts := ⟨hub 0, haux _ (by change n ≤ n + 0; omega)⟩
    let cut : Set T.verts := {x | x.val = hub idx.succ ∨ x.val = leaf idx.succ}
    have hr : r ∉ cut := by
      rintro (h | h)
      · have hd := congrArg Fin.val h
        change n + 0 = n + (j + 1) at hd
        omega
      · have hd := congrArg Fin.val h
        change n + 0 = n + (es.length + 1 + (j + 1)) at hd
        omega
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      ht.connected.preconnected.exists_adj_of_mem_of_notMem (s := cut) (u := u)
        (Or.inl rfl) hr
    have ha : (Graph (instanceOf n k es)).Adj x.val y.val := T.adj_sub hxy
    have hx' : x.val = hub idx.succ := by
      rcases hx with h | h
      · exact h
      · exact False.elim (hy (Or.inl (leaf_neighbor he (h ▸ ha))))
    have hc := terminal_neighbor he (hx' ▸ ha) (fun h => hy (Or.inr h))
    change es[j]'hj = (a.val, b.val) at hget
    simp only [idx, Fin.getElem_fin, hget] at hc
    refine hc.imp (fun h => ?_) (fun h => ?_)
    · have : candidate (es := es) a = y.val := Fin.ext h.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this ▸ y.property⟩
    · have : candidate (es := es) b = y.val := Fin.ext h.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this ▸ y.property⟩
  obtain ⟨D, hCD, hD⟩ := Finset.exists_superset_card_eq hkC (by simpa using hk)
  exact ⟨D, hD, fun _ _ h => (covers h).imp (@hCD _) (@hCD _)⟩

private abbrev restrictTree {V : Type} {G : SimpleGraph V} {S : Set V}
    (H : SimpleGraph S) (hH : H ≤ G.induce S) : G.Subgraph where
  verts := S
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, ha⟩ => hH ha
  edge_vert := fun ⟨hu, _, _⟩ => hu
  symm := ⟨fun _ _ ⟨hu, hv, ha⟩ => ⟨hv, hu, ha.symm⟩⟩

private theorem cover_feasible {n k : ℕ} {es : List (ℕ × ℕ)} (he : Valid n es)
    (C : Finset (Fin n)) (hk : C.card = k)
    (hC : (edgeGraph n es).IsVertexCover (C : Set (Fin n))) :
    KSpanningTreeFeasible (instanceOf n k es) := by
  classical
  let S : Set (Vertex n es) := ↑(chosen (es := es) C)
  let H := (Graph (instanceOf n k es)).induce S
  have hmem (u : Vertex n es) (hu : n ≤ u.val) : u ∈ S :=
    Finset.mem_union_right _ (mem_auxiliary.mpr hu)
  let Hubs (j : Fin (es.length + 1)) : S :=
    ⟨hub j, hmem _ (by change n ≤ n + j.val; omega)⟩
  let Leaves (j : Fin (es.length + 1)) : S :=
    ⟨leaf j, hmem _ (by change n ≤ n + (es.length + 1 + j.val); omega)⟩
  let Cand (u : Fin n) (hu : u ∈ C) : S :=
    ⟨candidate u, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩)⟩
  have candRoot (u : Fin n) (hu : u ∈ C) : H.Adj (Cand u hu) (Hubs 0) := by
    apply adj_of_entry (k := k) he (w := 2)
    exact List.mem_append_left _ (List.mem_append_left _ (mem_stems.mpr ⟨u.isLt, rfl, rfl⟩))
  have hubReach (j : Fin (es.length + 1)) : H.Reachable (Hubs j) (Hubs 0) := by
    refine Fin.cases SimpleGraph.Reachable.rfl (fun idx => ?_) j
    obtain ⟨h₁, h₂⟩ := he es[idx] (List.getElem_mem idx.isLt)
    let a : Fin n := ⟨es[idx].1, h₁.trans h₂⟩
    let b : Fin n := ⟨es[idx].2, h₂⟩
    have hab : (edgeGraph n es).Adj a b :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), Or.inl (List.getElem_mem idx.isLt)⟩
    have hit : ∃ u : Fin n, u ∈ C ∧ (u.val = es[idx].1 ∨ u.val = es[idx].2) := by
      rcases hC hab with ha | hb
      · exact ⟨a, ha, Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr rfl⟩
    obtain ⟨u, hu, hidx⟩ := hit
    have adj : H.Adj (Cand u hu) (Hubs idx.succ) := by
      apply adj_of_entry (k := k) he (w := 2)
      exact List.mem_append_right _
        (mem_links.mpr ⟨idx, hidx, by change n + (idx.val + 1) = n + 1 + idx; omega, rfl⟩)
    exact adj.symm.reachable.trans (candRoot u hu).reachable
  have leafAdj (j) : H.Adj (Hubs j) (Leaves j) :=
    adj_of_entry he (pendant_mem n k es j)
  have reach (x : S) : H.Reachable x (Hubs 0) := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp x.property) with hc | ha
    · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hc
      have hx : Cand u hu = x := Subtype.ext heq
      rw [← hx]
      exact (candRoot u hu).reachable
    · have h₁ := mem_auxiliary.mp ha
      have h₂ := x.val.isLt
      by_cases hb : x.val.val ≤ n + es.length
      · let j : Fin (es.length + 1) := ⟨x.val.val - n, by omega⟩
        have hx : Hubs j = x := Subtype.ext (Fin.ext (by
          change n + (x.val.val - n) = x.val.val
          omega))
        rw [← hx]
        exact hubReach j
      · let j : Fin (es.length + 1) := ⟨x.val.val - (n + es.length + 1), by omega⟩
        have hx : Leaves j = x := Subtype.ext (Fin.ext (by
          change n + (es.length + 1 + (x.val.val - (n + es.length + 1))) = x.val.val
          omega))
        rw [← hx]
        exact (leafAdj j).symm.reachable.trans (hubReach j)
  let instNonempty : Nonempty S := ⟨Hubs 0⟩
  have hconn : H.Connected := ⟨fun a b => (reach a).trans (reach b).symm⟩
  obtain ⟨R, hRH, hR⟩ := hconn.exists_isTree_le
  let T := restrictTree R hRH
  have hTR : T.coe = R := by
    ext x y
    change (∃ (hx : x.val ∈ S) (hy : y.val ∈ S), R.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ↔ _
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.property, y.property, h⟩⟩
  have ht : T.coe.IsTree := hTR.symm ▸ hR
  have hsize : T.verts.ncard = k + 2 * es.length + 2 := by
    change (↑(chosen (es := es) C) : Set (Vertex n es)).ncard = _
    rw [Set.ncard_coe_finset, card_chosen, hk]
  have hzero : free T = Finset.univ.map pendantEdge := by
    apply Finset.Subset.antisymm (free_subset T)
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    let instNontrivial : Nontrivial S := nontrivial_of_ne (Hubs j) (Leaves j) (leafAdj j).ne
    obtain ⟨u, hu⟩ := hR.connected.preconnected.exists_adj_of_nontrivial (Leaves j)
    have eq : u = Hubs j := Subtype.ext (leaf_neighbor he (hRH hu))
    have hr : R.Adj (Hubs j) (Leaves j) := by simpa only [eq] using hu.symm
    have ha : T.Adj (hub j) (leaf j) :=
      ⟨(Hubs j).property, (Leaves j).property, hr⟩
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ha, ⟨j, rfl⟩⟩
  have hsum := tree_partition ht
  rw [hzero, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hsum
  refine ⟨T, ht, hsize.ge, ?_⟩
  rw [weight_sum he]
  change 2 * (paid T).card ≤ 2 * (k + es.length) + 1
  omega

/-! ## Writing the reduction in polynomial time -/

open Cslib.Complexity Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Each pending index reserves enough space for its output block.
private noncomputable def countdownState (p : Polynomial ℕ) (ctx fuel out : Bits) : Bits :=
  let key := delimit ctx ++ fuel
  delimit key ++
    (delimit (List.replicate ((Polynomial.X * p).eval key.length) false) ++ out)

private noncomputable def nextBlock (p : Polynomial ℕ) (f : Bits → Bits) (key out : Bits) : Bits :=
  let ctx := firstFrame key
  let rest := (afterFrame key).tail
  countdownState p ctx rest (f (delimit ctx ++ rest) ++ out)

private def emitStep (advance : Bits → Bits → Bits) (s : Bits) : Bits :=
  let key := firstFrame s
  let block := advance key (afterFrame (afterFrame s))
  if !(afterFrame key).isEmpty && decide (block.length ≤ s.length) then block else s

private theorem polyState {ctx fuel out : Bits → Bits} (p : Polynomial ℕ)
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) (ho : IsPolyTime out) :
    IsPolyTime fun s => countdownState p (ctx s) (fuel s) (out s) := by
  have h := polyPack hc hf
  exact polyPack h (polyPack (h.comp (polySize (Polynomial.X * p))) ho)

private theorem polyEmitStep (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (emitStep (nextBlock p f)) := by
  let hc := polyFirstFrame.comp polyFirstFrame
  let hfuel := polyFirstFrame.comp polyAfterFrame
  let htail := hfuel.comp polyTail
  have hn := polyState p hc htail
    (polyAppend ((polyPack hc htail).comp hf) (polyAfterFrame.comp polyAfterFrame))
  have hl := (polyPair polyId hn).comp polyLengthLe
  exact polyIte (IsPolyTime.combine Bool.and (polyNotB (hfuel.comp polyIsEmpty)) hl) hn polyId

private theorem countdown_run (p : Polynomial ℕ) (f : Bits → Bits)
    (hp : ∀ s, (f s).length ≤ p.eval s.length) (ctx out : Bits) (m t : ℕ) (ht : m ≤ t) :
    afterFrame (afterFrame ((emitStep (nextBlock p f))^[t]
      (countdownState p ctx (List.replicate m false) out))) =
      (List.range m).flatMap (fun j => f (delimit ctx ++ List.replicate j false)) ++ out := by
  induction t generalizing m out with
  | zero =>
    have : m = 0 := by omega
    simp [this, countdownState]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
      have h : emitStep (nextBlock p f) (countdownState p ctx [] out) =
          countdownState p ctx [] out := by
        simp only [emitStep, countdownState, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      simpa only [List.replicate_zero, h] using ih out 0 (by omega)
    | succ m =>
      let key := delimit ctx ++ List.replicate m false
      have hl : (delimit ctx ++ List.replicate (m + 1) false).length = key.length + 1 := by
        simp [key, Nat.add_assoc]
      have hmono := TM2Composition.eval_mono p (Nat.le_succ key.length)
      have hpad : (Polynomial.X * p).eval key.length + (f key).length ≤
          (Polynomial.X * p).eval (key.length + 1) := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hmono) ((hp key).trans hmono)
      have hlen : (countdownState p ctx (List.replicate m false) (f key ++ out)).length ≤
          (countdownState p ctx (List.replicate (m + 1) false) out).length := by
        have size (u v : Bits) : (countdownState p ctx u v).length =
            2 * (delimit ctx ++ u).length + 1 +
              (2 * (Polynomial.X * p).eval (delimit ctx ++ u).length + 1 + v.length) := by
          simp only [countdownState, List.length_append, length_delimit, List.length_replicate]
        rw [size, size, hl]
        change 2 * key.length + 1 + (2 * (Polynomial.X * p).eval key.length + 1 +
          (f key ++ out).length) ≤ _
        simp only [List.length_append]
        omega
      have hstep : emitStep (nextBlock p f)
          (countdownState p ctx (List.replicate (m + 1) false) out) =
          countdownState p ctx (List.replicate m false) (f key ++ out) := by
        simp only [emitStep, nextBlock, countdownState, firstFrame_delimit, afterFrame_delimit,
          List.replicate_succ, List.tail_cons, List.isEmpty_cons, Bool.not_false, Bool.true_and,
          key]
        exact ite_eq_left (decide_eq_true hlen)
      rw [hstep, ih (f key ++ out) m (by omega)]
      simp [List.range_succ, List.append_assoc, key]

private def writeRange (f : Bits → Bits) (ctx tally : Bits) : Bits :=
  (List.range tally.length).flatMap fun j => f (delimit ctx ++ List.replicate j false)

private theorem polyWriteRange {f ctx tally : Bits → Bits}
    (hf : IsPolyTime f) (hc : IsPolyTime ctx) (ht : IsPolyTime tally) :
    IsPolyTime fun x => writeRange f (ctx x) (tally x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hi := polyState p hc (ht.comp (polySize Polynomial.X)) (polyConst [])
  have he := (polyEmitStep p hf).iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, emitStep, Nat.add_zero]
    split
    · rename_i h
      exact Nat.mul_le_mul_left _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
    · exact le_rfl)
  convert hi.comp (he.comp (polyAfterFrame.comp polyAfterFrame)) using 2 with x
  symm
  simp only [Function.comp_apply, Polynomial.eval_X]
  rw [countdown_run p f hp, List.append_nil]
  · rfl
  · simp only [length_bitEncode_bits, countdownState, List.length_append, length_delimit,
      List.length_replicate, List.length_nil]
    omega

private def natBits (s : Bits) : Bits := encodeNat s.length

private theorem polyNatBits : IsPolyTime natBits := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro s
  let tape : (q : EmitSS.K) → List (EmitSS.Γ q) :=
    Function.update (fun _ => []) .A (s.map fun _ => EmitSS.U)
  obtain ⟨v, u, hr, ho, _⟩ := UnaryNat.run_raw s.length [] false tape
    (by simp [tape, TM2Program.cnt]) (by simp [tape]) (by simp [tape]) (by simp [tape])
    (by simp [tape])
  exact ⟨v, u, by simpa [UnaryNat.component, tape] using hr, by simpa [natBits] using ho⟩

private def edgeBitsOf (a b : Bits) (w : ℕ) : Bits :=
  delimit (delimit a ++ (delimit b ++ encodeNat w))

private theorem polyEdgeBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (w : ℕ) : IsPolyTime fun s => edgeBitsOf (a s) (b s) w :=
  (polyPack ha (polyPack hb (polyConst (encodeNat w)))).comp polyDelimit

private abbrev Writer := {f : Bits → Bits // IsPolyTime f}

private def appendOutput (a b : Writer) : Writer := ⟨_, polyAppend a.property b.property⟩

private def packOutput (a b : Writer) : Writer := ⟨_, polyPack a.property b.property⟩

private def numberOutput (a : Writer) : Writer := ⟨_, a.property.comp polyNatBits⟩

private def constantOutput (s : Bits) : Writer := ⟨_, polyConst s⟩

private def firstOutput (a : Writer) : Writer := ⟨_, a.property.comp polyFirstFrame⟩

private def restOutput (a : Writer) : Writer := ⟨_, a.property.comp polyAfterFrame⟩

private def weightedEdge (a b : Writer) (w : ℕ) : Writer :=
  ⟨_, polyEdgeBits a.property b.property w⟩

private def stemWriter : Writer :=
  weightedEdge (numberOutput ⟨_, polyAfterFrame⟩) (numberOutput ⟨_, polyFirstFrame⟩) 2

private def pendantWriter : Writer :=
  let params : Writer := ⟨_, polyFirstFrame⟩
  let hub := appendOutput (firstOutput params) ⟨_, polyAfterFrame⟩
  let offset := appendOutput (constantOutput [false]) (restOutput params)
  weightedEdge (numberOutput hub) (numberOutput (appendOutput hub offset)) 0

private def linkWriter : Writer :=
  let params : Writer := ⟨_, polyFirstFrame⟩
  let index : Writer := ⟨_, polyAfterFrame⟩
  let edge : Writer := ⟨_, polyFrameAt (numberOutput index).property (restOutput params).property⟩
  let terminal := numberOutput
    (appendOutput (firstOutput params) (appendOutput (constantOutput [false]) index))
  appendOutput (weightedEdge (firstOutput edge) terminal 2)
    (weightedEdge (restOutput edge) terminal 2)

private def unaryField (front : Bool) : Bits → Bits :=
  scan (fun q b => (q && b, if (if front then q && b else !q) then [b] else []))
    (fun _ => []) true

private theorem unaryField_encode (n : ℕ) (tail : Bits) :
    unaryField true (List.replicate n true ++ false :: tail) = List.replicate n true ∧
    unaryField false (List.replicate n true ++ false :: tail) = tail := by
  have doneFront (xs : Bits) : scan
      (fun q b => (q && b, if (if true then q && b else !q) then [b] else []))
      (fun _ => []) false xs = [] := by
    induction xs with
    | nil => rfl
    | cons b xs ih => exact ih
  have doneBack (xs : Bits) : scan
      (fun q b => (q && b, if (if false then q && b else !q) then [b] else []))
      (fun _ => []) false xs = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => exact congrArg (b :: ·) ih
  induction n with
  | zero => exact ⟨doneFront tail, doneBack tail⟩
  | succ n ih => exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private def vcEdges (x : Bits) : Bits :=
  firstFrame (afterFrame (CliqueCorrect.cliqueToDensest x))

private def rangeOutput (entry params count : Writer) : Writer :=
  ⟨_, polyWriteRange entry.property params.property count.property⟩

private def writeInstance : Writer :=
  let k : Writer := ⟨unaryField true, polyScan _ _ _⟩
  let suffix : Writer := ⟨unaryField false, polyScan _ _ _⟩
  let n : Writer := ⟨_, suffix.property.comp k.property⟩
  let edges : Writer := ⟨vcEdges,
    (CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame⟩
  let m : Writer := ⟨FrameMap.frameMarks ∘ edges.val,
    edges.property.comp (polyScan FrameMap.marksStep (fun _ => []) false)⟩
  let aux := appendOutput (appendOutput m m) (constantOutput [false, false])
  let budget := appendOutput (appendOutput (appendOutput k m) (appendOutput k m))
    (constantOutput [false])
  let stems := rangeOutput stemWriter n n
  let leaves := rangeOutput pendantWriter (packOutput n m) (appendOutput (constantOutput [false]) m)
  let links := rangeOutput linkWriter (packOutput n edges) m
  packOutput (numberOutput (appendOutput n aux))
    (packOutput (appendOutput (appendOutput stems leaves) links)
      (packOutput (numberOutput (appendOutput k aux)) (numberOutput budget)))

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem edgeBits_encode (a b w : ℕ) :
    edgeBitsOf (encodeNat a) (encodeNat b) w = delimit (bitEncode (a, b, w)) := by
  have eq : bitEncode (a, b, w) =
      delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode w) := rfl
  simp only [edgeBitsOf, eq, BinaryNatEncoding.bitEncode_nat]

private theorem encode_writeRange_stems (n : Bits) :
    writeRange stemWriter.val n n = bitEncode (stems n.length) := by
  rw [writeRange, stems, bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp [stemWriter, weightedEdge, numberOutput, Function.comp_apply, natBits, edgeBits_encode]

private theorem encode_writeRange_pendants (n m : Bits) :
    writeRange pendantWriter.val (delimit n ++ m) (false :: m) =
      bitEncode (pendants n.length m.length) := by
  rw [writeRange, pendants, bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp [pendantWriter, weightedEdge, numberOutput, firstOutput, restOutput,
    appendOutput, constantOutput, Function.comp_apply, natBits, edgeBits_encode,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem encode_writeRange_links (n m : Bits) (es : List (ℕ × ℕ))
    (hm : m.length = es.length) :
    writeRange linkWriter.val (delimit n ++ bitEncode es) m = bitEncode (links n.length es) := by
  rw [writeRange, hm]
  conv_rhs => rw [links, bitEncode_eq_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j hj
  have hj := List.mem_range.mp hj
  have hval : frameAt (encodeNat j) (bitEncode es) = bitEncode es[j] := by
    have blocks : undelimitBlocks (bitEncode es) = some (es.map bitEncode) :=
      undelimitBlocks_flatten_delimit (es.map bitEncode)
    rw [frameAt, blocks, decode_encodeNat]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rcases e : es[j] with ⟨u, v⟩
  rw [e] at hval
  have hu : firstFrame (bitEncode (u, v)) = encodeNat u := by
    change firstFrame (delimit (encodeNat u) ++ encodeNat v) = _
    simp
  have hv : afterFrame (bitEncode (u, v)) = encodeNat v := by
    change afterFrame (delimit (encodeNat u) ++ encodeNat v) = _
    simp
  simp only [linkWriter, weightedEdge, numberOutput, firstOutput, restOutput,
    appendOutput, constantOutput, Function.comp_apply, afterFrame_delimit, firstFrame_delimit,
    natBits, List.length_replicate,
    hval, hu, hv, List.length_append, List.length_cons, List.getElem?_eq_getElem hj, e,
    Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp [edgeBits_encode, Nat.add_comm, Nat.add_left_comm]

private theorem writeInstance_encode (k n : ℕ) (bits : Bits)
    (hl : bits.length = (pairs n).length) :
    writeInstance.val (encodeKG k n bits) =
      bitEncode (instanceOf n k (CliqueCorrect.edgesOfBits n bits)) := by
  let es := CliqueCorrect.edgesOfBits n bits
  have hs : vcEdges (encodeKG k n bits) = bitEncode es := by
    simp only [vcEdges, CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hl, ite_true]
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = _
    simp
  have hk : unaryField true (encodeKG k n bits) = List.replicate k true :=
    (unaryField_encode k _).1
  have hn : unaryField true (unaryField false (encodeKG k n bits)) = List.replicate n true := by
    rw [encodeKG, (unaryField_encode k _).2, (unaryField_encode n _).1]
  have hmarks : FrameMap.frameMarks (bitEncode es) = List.replicate es.length true := by
    change FrameMap.frameMarks ((es.map bitEncode).map delimit).flatten = _
    simpa only [List.length_map] using FrameMap.frameMarks_frames (es.map bitEncode)
  simp only [writeInstance, appendOutput, packOutput, numberOutput, rangeOutput, constantOutput,
    Function.comp_apply, List.cons_append, List.nil_append, hs, hk, hn, hmarks,
    encode_writeRange_stems,
    encode_writeRange_pendants, encode_writeRange_links _ _ _ (List.length_replicate ..),
    natBits, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have appendCode (xs ys : List (ℕ × ℕ × ℕ)) :
      bitEncode xs ++ bitEncode ys = bitEncode (xs ++ ys) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  simp only [appendCode]
  change _ = delimit (encodeNat (n + 2 * es.length + 2)) ++
    (delimit (bitEncode ((stems n ++ pendants n es.length) ++ links n es)) ++
      (delimit (encodeNat (k + 2 * es.length + 2)) ++ encodeNat (2 * (k + es.length) + 1)))
  refine congrArg₂ List.append (congrArg (fun z => delimit (encodeNat z)) ?_)
    (congrArg₂ List.append rfl
      (congrArg₂ List.append (congrArg (fun z => delimit (encodeNat z)) ?_)
        (congrArg encodeNat ?_))) <;> omega

private theorem marked_valid (n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length) :
    Valid n (CliqueCorrect.edgesOfBits n bs) := by
  rintro ⟨a, b⟩ h
  obtain ⟨⟨p, c⟩, hp, he⟩ := List.mem_filterMap.mp h
  cases c
  · cases he
  · obtain rfl : p = (a, b) := Option.some.inj he
    have hm : (a, b) ∈ ((pairs n).zip bs).map Prod.fst := List.mem_map.mpr ⟨_, hp, rfl⟩
    rw [List.map_fst_zip (by omega : (pairs n).length ≤ bs.length)] at hm
    exact mem_pairs.mp hm

private theorem edgeGraph_marked {n : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length) :
    edgeGraph n (CliqueCorrect.edgesOfBits n bs) = toGraph n bs := by
  have keys : ((pairs n).zip bs).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have ordered (a b : Fin n) (hab : a.val < b.val) :
      (a.val, b.val) ∈ CliqueCorrect.edgesOfBits n bs ↔ adjBits n bs a.val b.val = true := by
    have hm : (a.val, b.val) ∈ ((pairs n).zip bs).map Prod.fst := by
      rw [keys]
      exact mem_pairs.mpr ⟨hab, b.isLt⟩
    obtain ⟨⟨p, c⟩, hpc, hp⟩ := List.mem_map.mp hm
    dsimp only at hp
    subst p
    have hc : adjBits n bs a.val b.val = c := by
      rw [adjBits, min_eq_left hab.le, max_eq_right hab.le,
        KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) hpc]
      rfl
    rw [hc]
    constructor
    · intro h
      obtain ⟨⟨p, d⟩, hpd, hp⟩ := List.mem_filterMap.mp h
      cases d
      · cases hp
      · obtain rfl : p = (a.val, b.val) := Option.some.inj hp
        have hd := KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) hpd
        have he := KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) hpc
        rw [he] at hd
        exact Option.some.inj hd
    · rintro rfl
      exact List.mem_filterMap.mpr ⟨((a.val, b.val), true), hpc, rfl⟩
  have directed (u v : Fin n) (h : u.val < v.val) :
      (edgeGraph n (CliqueCorrect.edgesOfBits n bs)).Adj u v ↔ (toGraph n bs).Adj u v := by
    have hn : u ≠ v := fun e => h.ne (congrArg Fin.val e)
    have hr : (v.val, u.val) ∉ CliqueCorrect.edgesOfBits n bs :=
      fun hm => h.not_gt (marked_valid n bs hl _ hm).1
    change (u ≠ v ∧ ((u.val, v.val) ∈ _ ∨ (v.val, u.val) ∈ _)) ↔
      u ≠ v ∧ adjBits n bs u.val v.val = true
    simp [hn, hr, ordered u v h]
  ext u v
  rcases lt_trichotomy u.val v.val with h | h | h
  · exact directed u v h
  · obtain rfl := Fin.ext h
    simp
  · exact ⟨fun e => ((directed v u h).mp e.symm).symm,
      fun e => ((directed v u h).mpr e.symm).symm⟩

private def convert (x : Bits) : Bits :=
  if (CliqueCorrect.cliqueToDensest x).isEmpty then [] else writeInstance.val x

private theorem convert_correct (x : Bits) : vertexCoverDec x = kSpanningTreeDec (convert x) := by
  classical
  have reject : kSpanningTreeDec [] = false := rfl
  cases hx : decodeKG x with
  | none => rw [convert, CliqueCorrect.cliqueToDensest, hx]; exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bs⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hl : bs.length = (pairs n).length
    · have nonempty : (CliqueCorrect.cliqueToDensest (encodeKG k n bs)).isEmpty = false := by
        simp only [CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hl, ite_true]
        change (delimit (encodeNat n) ++ _ : Bits).isEmpty = false
        cases encodeNat n <;> rfl
      have out : convert (encodeKG k n bs) = bitEncode (instanceOf n k
          (CliqueCorrect.edgesOfBits n bs)) := by
        simp only [convert, nonempty, Bool.false_eq_true, ite_false]
        exact writeInstance_encode k n bs hl
      have hvalid := marked_valid n bs hl
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, out, kSpanningTreeDec, bitDecode_bitEncode]
      simp only [hl, true_and, decide_eq_true_eq, wellFormed_iff hvalid]
      rw [← edgeGraph_marked hl]
      exact ⟨fun ⟨C, hc, cov⟩ => ⟨by simpa [← hc] using Finset.card_le_univ C,
        cover_feasible hvalid C hc cov⟩, fun ⟨hk, hf⟩ => feasible_cover hvalid hk hf⟩
    · have hno : vertexCoverDec (encodeKG k n bs) = false := by
        apply Bool.eq_false_iff.mpr
        intro hs
        exact hl ((kgDec_encodeKG_eq_true.mp hs).1)
      simp only [hno, convert, CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hl, ite_false,
        List.isEmpty_nil, ite_true, reject]

/-- **SAT reduces to K-SPANNING TREE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM K-SPANNING TREE; Ravi,
Sundaram, Marathe, Rosenkrantz, and Ravi (1996), Theorem 2.1. -/
public theorem satDec_polyManyOneRed_kSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kSpanningTreeDec := by
  exact (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
    ⟨convert, polyIte (CliqueReduction.isPolyTime_cliqueToDensest.comp polyIsEmpty)
      (polyConst []) writeInstance.property, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
