/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Fin

/-!
# INDEPENDENT SET reduces to INDEPENDENT SET on banner-free graphs

This module proves `indSetDec_polyManyOneRed_independentSetBannerFree`, via Poljak's subdivision:
each edge becomes a path of three edges through two new vertices, one isolated vertex is added,
and the bound grows by the number of edges plus one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-! ### Poljak's subdivision of an edge list -/

-- The three edges of the path replacing edge `p.1`, which has index `p.2`.
private def block (n : ℕ) (p : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(p.1.1, n + 2 * p.2), (n + 2 * p.2, n + 2 * p.2 + 1), (n + 2 * p.2 + 1, p.1.2)]

-- Poljak's subdivision of an edge list on `n` vertices.
private def subdivide (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap (block n)

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_subdivide {x y : ℕ} : (x, y) ∈ subdivide n es ↔ ∃ j, ∃ h : j < es.length,
    (x = es[j].1 ∧ y = n + 2 * j) ∨ (x = n + 2 * j ∧ y = n + 2 * j + 1) ∨
      (x = n + 2 * j + 1 ∧ y = es[j].2) := by
  simp only [subdivide, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, block, List.mem_cons,
    List.mem_nil_iff, or_false, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨u, v, j, hj, h⟩
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj
    refine ⟨j, hlt, ?_⟩
    rw [heq]
    exact h
  · rintro ⟨j, hj, h⟩
    exact ⟨es[j].1, es[j].2, j, by simp [hj], h⟩

-- `S` contains no listed edge between two distinct of its elements.
private def Indep (L : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x, y) ∉ L

-- The block of a subdivision vertex.
private def blockOf (n x : ℕ) : ℕ := (x - n) / 2

private theorem blockOf_a (j : ℕ) : blockOf n (n + 2 * j) = j := by unfold blockOf; omega
private theorem blockOf_b (j : ℕ) : blockOf n (n + 2 * j + 1) = j := by unfold blockOf; omega

-- From an independent set of the original graph to one of the subdivision. Edge `j` is
-- `{u_j, v_j}`, and its path is `u_j, n + 2j, n + 2j + 1, v_j`. An independent set `S` of the
-- original graph extends by the isolated vertex `n + 2m` and, for each `j`, the new vertex
-- `n + 2j + 1` when `u_j ∈ S` and `n + 2j` otherwise.
private theorem forward (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {S : Finset ℕ} (hS : ∀ x ∈ S, x < n)
    (hI : Indep es S) :
    ∃ T : Finset ℕ, (∀ x ∈ T, x < n + 2 * es.length + 1) ∧ T.card = S.card + es.length + 1 ∧
      Indep (subdivide n es) T := by
  classical
  set m := es.length
  let pick : ℕ → ℕ := fun j =>
    if h : j < m then (if es[j].1 ∈ S then n + 2 * j + 1 else n + 2 * j) else n
  have pick_cases (j : ℕ) (hj : j < m) :
      (es[j].1 ∈ S ∧ pick j = n + 2 * j + 1) ∨ (es[j].1 ∉ S ∧ pick j = n + 2 * j) := by
    by_cases h : es[j].1 ∈ S
    · exact Or.inl ⟨h, by simp [pick, hj, h]⟩
    · exact Or.inr ⟨h, by simp [pick, hj, h]⟩
  have blockOf_pick (j : ℕ) (hj : j < m) : blockOf n (pick j) = j := by
    rcases pick_cases j hj with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact blockOf_b j
    · exact blockOf_a j
  have pick_ge (j : ℕ) (hj : j < m) : n ≤ pick j ∧ pick j < n + 2 * m := by
    rcases pick_cases j hj with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  let P : Finset ℕ := (Finset.range m).image pick
  let T : Finset ℕ := S ∪ P ∪ {n + 2 * m}
  have hP : ∀ x ∈ P, ∃ j < m, pick j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  have memT {x : ℕ} : x ∈ T ↔ x ∈ S ∨ (∃ j < m, pick j = x) ∨ x = n + 2 * m := by
    simp only [T, P, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton, or_assoc]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx
    rcases memT.mp hx with h | ⟨j, hj, rfl⟩ | rfl
    · have := hS x h; omega
    · have := pick_ge j hj; omega
    · omega
  · have hinj : Set.InjOn pick (Finset.range m : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      rw [← blockOf_pick a ha', ← blockOf_pick b hb', hab]
    have hcardP : P.card = m := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hdisj1 : Disjoint S P := by
      rw [Finset.disjoint_left]
      intro x hxS hxP
      obtain ⟨j, hj, rfl⟩ := hP x hxP
      have := hS _ hxS
      have := pick_ge j hj
      omega
    have hdisj2 : Disjoint (S ∪ P) {n + 2 * m} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hS _ h; omega
      · obtain ⟨j, hj, hpj⟩ := hP _ h
        have := pick_ge j hj
        omega
    simp only [T, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hcardP, Finset.card_singleton]
  · intro x hx y hy hxy hmem
    obtain ⟨j, hj, h⟩ := mem_subdivide.mp hmem
    have hej := hes es[j] (List.getElem_mem hj)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `x = u_j` and `y = n + 2j`
      have hxS : es[j].1 ∈ S := by
        rcases memT.mp hx with h | ⟨i, hi, hpi⟩ | h
        · exact h
        · have := pick_ge i hi; omega
        · omega
      rcases memT.mp hy with h | ⟨i, hi, hpi⟩ | h
      · have := hS _ h; omega
      · have hij : i = j := by
          have := blockOf_pick i hi
          rw [hpi, blockOf_a] at this
          exact this.symm
        subst hij
        rcases pick_cases i hi with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact h hxS
      · omega
    · -- `x = n + 2j` and `y = n + 2j + 1`
      rcases memT.mp hx with h | ⟨i, hi, hpi⟩ | h
      · have := hS _ h; omega
      · rcases memT.mp hy with h' | ⟨i', hi', hpi'⟩ | h'
        · have := hS _ h'; omega
        · have hi_eq : i = j := by
            have := blockOf_pick i hi
            rw [hpi, blockOf_a] at this
            exact this.symm
          have hi'_eq : i' = j := by
            have := blockOf_pick i' hi'
            rw [hpi', blockOf_b] at this
            exact this.symm
          subst hi_eq hi'_eq
          omega
        · omega
      · omega
    · -- `x = n + 2j + 1` and `y = v_j`
      have hyS : es[j].2 ∈ S := by
        rcases memT.mp hy with h | ⟨i, hi, hpi⟩ | h
        · exact h
        · have := pick_ge i hi; omega
        · omega
      rcases memT.mp hx with h | ⟨i, hi, hpi⟩ | h
      · have := hS _ h; omega
      · have hij : i = j := by
          have := blockOf_pick i hi
          rw [hpi, blockOf_b] at this
          exact this.symm
        subst hij
        rcases pick_cases i hi with ⟨hu, _⟩ | ⟨_, h⟩
        · exact hI _ hu _ hyS (by omega) (by
            have : (es[i].1, es[i].2) = es[i] := rfl
            rw [this]; exact List.getElem_mem hi)
        · omega
      · omega

-- From an independent set of the subdivision to one of the original graph. An independent set
-- `T` of the subdivision holds at most one new vertex of each path, and no new vertex of a path
-- whose two ends it holds; dropping the end `u_j` of each such path from the original vertices
-- of `T` leaves an independent set of at least `|T| - m - 1` vertices.
private theorem backward (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {T : Finset ℕ}
    (hT : ∀ x ∈ T, x < n + 2 * es.length + 1) (hI : Indep (subdivide n es) T) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < n) ∧ T.card ≤ S.card + es.length + 1 ∧ Indep es S := by
  classical
  set m := es.length
  have mem_a (j : ℕ) (hj : j < m) : (es[j].1, n + 2 * j) ∈ subdivide n es :=
    mem_subdivide.mpr ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
  have mem_ab (j : ℕ) (hj : j < m) : (n + 2 * j, n + 2 * j + 1) ∈ subdivide n es :=
    mem_subdivide.mpr ⟨j, hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have mem_b (j : ℕ) (hj : j < m) : (n + 2 * j + 1, es[j].2) ∈ subdivide n es :=
    mem_subdivide.mpr ⟨j, hj, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let T0 := T.filter (· < n)
  let T1 := T.filter (fun x => n ≤ x ∧ x < n + 2 * m)
  let T2 := T.filter (fun x => n + 2 * m ≤ x)
  let B := (Finset.range m).filter (fun j => ∃ h : j < m, es[j].1 ∈ T ∧ es[j].2 ∈ T)
  let fst : ℕ → ℕ := fun j => (es.getD j (0, 0)).1
  let S := T0 \ B.image fst
  have hsplit : T.card ≤ T0.card + T1.card + T2.card := by
    have h : T ⊆ T0 ∪ T1 ∪ T2 := by
      intro x hx
      simp only [T0, T1, T2, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : x < n
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · by_cases h2 : x < n + 2 * m
        · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
        · exact Or.inr ⟨hx, by omega⟩
    calc T.card ≤ (T0 ∪ T1 ∪ T2).card := Finset.card_le_card h
      _ ≤ (T0 ∪ T1).card + T2.card := Finset.card_union_le _ _
      _ ≤ T0.card + T1.card + T2.card := by
          have := Finset.card_union_le T0 T1
          omega
  have hT2 : T2.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [T2, Finset.mem_filter] at ha hb
    have := hT a ha.1
    have := hT b hb.1
    omega
  have hT1 : T1.card + B.card ≤ m := by
    have hmaps : ∀ x ∈ T1, blockOf n x ∈ Finset.range m \ B := by
      intro x hx
      simp only [T1, Finset.mem_filter] at hx
      obtain ⟨hxT, hnx, hxm⟩ := hx
      have hj : blockOf n x < m := by unfold blockOf; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, fun hB => ?_⟩
      simp only [B, Finset.mem_filter] at hB
      obtain ⟨_, _, hu, hv⟩ := hB
      obtain ⟨h1, h2⟩ := hes _ (List.getElem_mem hj)
      rcases Nat.even_or_odd (x - n) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hx' : x = n + 2 * blockOf n x := by unfold blockOf; omega
        have hmem := mem_a (blockOf n x) hj
        rw [← hx'] at hmem
        exact hI _ hu _ hxT (by omega) hmem
      · have hx' : x = n + 2 * blockOf n x + 1 := by unfold blockOf; omega
        have hmem := mem_b (blockOf n x) hj
        rw [← hx'] at hmem
        exact hI _ hxT _ hv (by omega) hmem
    have hinj : Set.InjOn (blockOf n) (T1 : Set ℕ) := by
      intro a ha b hb hab
      simp only [T1, Finset.coe_filter] at ha hb
      obtain ⟨haT, hna, ham⟩ := ha
      obtain ⟨hbT, hnb, hbm⟩ := hb
      by_contra hne
      have hj : blockOf n a < m := by unfold blockOf; omega
      have hab' : (a = n + 2 * blockOf n a ∧ b = n + 2 * blockOf n a + 1) ∨
          (b = n + 2 * blockOf n a ∧ a = n + 2 * blockOf n a + 1) := by
        unfold blockOf at hab ⊢; omega
      generalize blockOf n a = j at hj hab'
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hI _ haT _ hbT hne (mem_ab j hj)
      · exact hI _ hbT _ haT (Ne.symm hne) (mem_ab j hj)
    have h1 : T1.card ≤ (Finset.range m \ B).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps x hx)
    have h2 : (Finset.range m \ B).card + B.card = m := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), Finset.card_range]
    omega
  have hS : S.card + B.card ≥ T0.card := by
    have h := Finset.le_card_sdiff (B.image fst) T0
    have h' := Finset.card_image_le (s := B) (f := fst)
    simp only [S]
    omega
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    simp only [S, T0, Finset.mem_sdiff, Finset.mem_filter] at hx
    exact hx.1.2
  · omega
  · intro x hx y hy hxy hmem
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hmem
    simp only [S, T0, Finset.mem_sdiff, Finset.mem_filter] at hx hy
    have hjB : j ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj, hj, by rw [hej]; exact hx.1.1, by rw [hej]; exact hy.1.1⟩
    exact hx.2 (Finset.mem_image.mpr ⟨j, hjB, by simp only [fst, List.getD_eq_getElem _ _ hj, hej]⟩)

/-! ### Well-formedness of the subdivided edge list -/

private theorem subdivide_bounds (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ}
    (h : (x, y) ∈ subdivide n es) :
    ∃ j, ∃ hj : j < es.length, es[j].1 < es[j].2 ∧ es[j].2 < n ∧
      ((x = es[j].1 ∧ y = n + 2 * j) ∨ (x = n + 2 * j ∧ y = n + 2 * j + 1) ∨
        (x = n + 2 * j + 1 ∧ y = es[j].2)) := by
  obtain ⟨j, hj, h⟩ := mem_subdivide.mp h
  exact ⟨j, hj, (hes _ (List.getElem_mem hj)).1, (hes _ (List.getElem_mem hj)).2, h⟩

private theorem subdivide_wf (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ∀ e ∈ subdivide n es, e.1 < n + 2 * es.length + 1 ∧ e.2 < n + 2 * es.length + 1 ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ subdivide n es := by
  rintro ⟨x, y⟩ he
  obtain ⟨j, hj, h1, h2, h⟩ := subdivide_bounds hes he
  refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
  obtain ⟨j', hj', h1', h2', h'⟩ := subdivide_bounds hes hr
  omega

private theorem subdivide_nodup (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (subdivide n es).Nodup := by
  unfold subdivide
  rw [List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · have hu := hes p.1 (List.mem_zipIdx_iff_getElem?.mp hp |> List.mem_of_getElem?)
    simp only [block, List.nodup_cons, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, and_true]
    omega
  · rw [List.pairwise_iff_getElem]
    intro i i' hi hi' hii'
    simp only [List.getElem_zipIdx, Function.onFun, List.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [List.length_zipIdx] at hi hi'
    have b1 := hes es[i] (List.getElem_mem hi)
    have b2 := hes es[i'] (List.getElem_mem hi')
    simp only [block, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h h'
    omega

/-! ### No banner -/

-- The adjacency relation of the subdivision, read on natural numbers.
private def Linked (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x, y) ∈ subdivide n es ∨ (y, x) ∈ subdivide n es

private theorem linked_cases (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ}
    (h : Linked n es x y) :
    ∃ j, ∃ hj : j < es.length, es[j].1 < es[j].2 ∧ es[j].2 < n ∧
      ((x = es[j].1 ∧ y = n + 2 * j) ∨ (x = n + 2 * j ∧ y = n + 2 * j + 1) ∨
        (x = n + 2 * j + 1 ∧ y = es[j].2) ∨ (y = es[j].1 ∧ x = n + 2 * j) ∨
        (y = n + 2 * j ∧ x = n + 2 * j + 1) ∨ (y = n + 2 * j + 1 ∧ x = es[j].2)) := by
  rcases h with h | h
  · obtain ⟨j, hj, h1, h2, h⟩ := subdivide_bounds hes h
    exact ⟨j, hj, h1, h2, by omega⟩
  · obtain ⟨j, hj, h1, h2, h⟩ := subdivide_bounds hes h
    exact ⟨j, hj, h1, h2, by omega⟩

-- An original vertex is adjacent only to new vertices.
private theorem linked_orig (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ} (h : Linked n es x y)
    (hx : x < n) :
    n ≤ y := by
  obtain ⟨j, hj, h1, h2, h⟩ := linked_cases hes h
  omega

-- A new vertex has at most one original neighbour.
private theorem linked_one_orig (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {s x y : ℕ}
    (hx : Linked n es s x) (hy : Linked n es s y) (hs : n ≤ s) (hxn : x < n) (hyn : y < n) :
    x = y := by
  obtain ⟨j, hj, h1, h2, h⟩ := linked_cases hes hx
  obtain ⟨j', hj', h1', h2', h'⟩ := linked_cases hes hy
  have hjj : j = j' := by omega
  subst hjj
  omega

-- A new vertex has at most one new neighbour.
private theorem linked_one_new (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {s x y : ℕ}
    (hx : Linked n es s x) (hy : Linked n es s y) (hs : n ≤ s) (hxn : n ≤ x) (hyn : n ≤ y) :
    x = y := by
  obtain ⟨j, hj, h1, h2, h⟩ := linked_cases hes hx
  obtain ⟨j', hj', h1', h2', h'⟩ := linked_cases hes hy
  omega

-- The subdivision has no induced banner (a cycle on four vertices with one pendant vertex). No two
-- original vertices are adjacent, and a new vertex has at most one original and at most one new
-- neighbour. So the vertex of degree three of a banner is original, its two neighbours on the
-- cycle are new, and so is the fourth vertex of the cycle; then those two neighbours are both the
-- one new neighbour of the fourth vertex, which is impossible.
private theorem not_banner (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ¬ graphP.IsIndContained
      (Cslib.Complexity.Karp.edgeGraph (n + 2 * es.length + 1) (subdivide n es)) := by
  rintro ⟨f⟩
  have adj (a b : Fin 5) (h : graphP.Adj a b) : Linked n es (f a) (f b) := by
    have h' := f.map_adj_iff.mpr h
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h'
    exact h'.2
  have e01 := adj 0 1 (by simp [graphP, Cslib.Complexity.Karp.edgeGraph])
  have e02 := adj 0 2 (by simp [graphP, Cslib.Complexity.Karp.edgeGraph])
  have e13 := adj 1 3 (by simp [graphP, Cslib.Complexity.Karp.edgeGraph])
  have e23 := adj 2 3 (by simp [graphP, Cslib.Complexity.Karp.edgeGraph])
  have e24 := adj 2 4 (by simp [graphP, Cslib.Complexity.Karp.edgeGraph])
  have ne (a b : Fin 5) (h : a ≠ b) : ((f a : Fin _) : ℕ) ≠ f b := fun h' =>
    h (f.injective (Fin.ext h'))
  have symm {x y : ℕ} (h : Linked n es x y) : Linked n es y x := h.symm
  -- `f 2` has the three distinct neighbours `f 0`, `f 3`, `f 4`, so it is an original vertex
  have h2 : ((f 2 : Fin _) : ℕ) < n := by
    by_contra hge'
    have hge : n ≤ ((f 2 : Fin _) : ℕ) := Nat.not_lt.mp hge'
    have n03 := ne 0 3 (by decide)
    have n04 := ne 0 4 (by decide)
    have n34 := ne 3 4 (by decide)
    rcases lt_or_ge ((f 0 : Fin _) : ℕ) n with h0 | h0 <;>
    rcases lt_or_ge ((f 3 : Fin _) : ℕ) n with h3 | h3 <;>
    rcases lt_or_ge ((f 4 : Fin _) : ℕ) n with h4 | h4
    · exact n03 (linked_one_orig hes (symm e02) e23 hge h0 h3)
    · exact n03 (linked_one_orig hes (symm e02) e23 hge h0 h3)
    · exact n04 (linked_one_orig hes (symm e02) e24 hge h0 h4)
    · exact n34 (linked_one_new hes e23 e24 hge h3 h4)
    · exact n34 (linked_one_orig hes e23 e24 hge h3 h4)
    · exact n04 (linked_one_new hes (symm e02) e24 hge h0 h4)
    · exact n03 (linked_one_new hes (symm e02) e23 hge h0 h3)
    · exact n03 (linked_one_new hes (symm e02) e23 hge h0 h3)
  have h0 := linked_orig hes (symm e02) h2
  have h3 := linked_orig hes e23 h2
  have h1 : n ≤ ((f 1 : Fin _) : ℕ) := by
    by_contra hlt
    exact ne 1 2 (by decide) (linked_one_orig hes e01 e02 h0 (Nat.not_le.mp hlt) h2)
  exact ne 0 3 (by decide) (linked_one_new hes (symm e01) e13 h1 h0 h3)

/-! ### Independent sets of `Fin` vertices -/

private theorem isIndepSet_iff {N : ℕ} {L : List (ℕ × ℕ)} (s : Finset (Fin N)) :
    (Cslib.Complexity.Karp.edgeGraph N L).IsIndepSet (s : Set (Fin N)) ↔
      Indep L (s.map Fin.valEmbedding) := by
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, Indep, Finset.mem_map,
    Fin.valEmbedding_apply, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hmem
    exact h ha hb (fun h' => hab (congrArg Fin.val h')) ⟨fun h' => hab (congrArg Fin.val h'),
      Or.inl hmem⟩
  · rintro h a ha b hb hab ⟨-, hmem | hmem⟩
    · exact h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (fun h' => hab (Fin.ext h')) hmem
    · exact h _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩ (fun h' => hab (Fin.ext h').symm) hmem

-- Poljak's identity, on the graphs of the edge lists: the subdivision with one isolated vertex
-- has an independent set of `k + m + 1` vertices exactly when the original graph has one of `k`.
private theorem feasible_iff (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) :
    (∃ s : Finset (Fin (n + 2 * es.length + 1)), k + es.length + 1 ≤ s.card ∧
      (Cslib.Complexity.Karp.edgeGraph (n + 2 * es.length + 1) (subdivide n es)).IsIndepSet
        (s : Set (Fin (n + 2 * es.length + 1)))) ↔
    (∃ s : Finset (Fin n), k ≤ s.card ∧
      (Cslib.Complexity.Karp.edgeGraph n es).IsIndepSet (s : Set (Fin n))) := by
  constructor
  · rintro ⟨s, hk, hs⟩
    rw [isIndepSet_iff] at hs
    obtain ⟨S, hSn, hcard, hS⟩ := backward hes (T := s.map Fin.valEmbedding)
      (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
        exact a.isLt) hs
    refine ⟨S.attachFin hSn, ?_, ?_⟩
    · rw [Finset.card_attachFin]
      rw [Finset.card_map] at hcard
      omega
    · rw [isIndepSet_iff]
      have : (S.attachFin hSn).map Fin.valEmbedding = S := by
        ext x
        simp only [Finset.mem_map, Finset.mem_attachFin, Fin.valEmbedding_apply]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hSn x hx⟩, hx, rfl⟩⟩
      rw [this]
      exact hS
  · rintro ⟨s, hk, hs⟩
    rw [isIndepSet_iff] at hs
    obtain ⟨T, hTn, hcard, hT⟩ := forward hes (S := s.map Fin.valEmbedding)
      (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
        exact a.isLt) hs
    refine ⟨T.attachFin hTn, ?_, ?_⟩
    · rw [Finset.card_attachFin, hcard, Finset.card_map]
      omega
    · rw [isIndepSet_iff]
      have : (T.attachFin hTn).map Fin.valEmbedding = T := by
        ext x
        simp only [Finset.mem_map, Finset.mem_attachFin, Fin.valEmbedding_apply]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hTn x hx⟩, hx, rfl⟩⟩
      rw [this]
      exact hT

/-! ### The adjacency bits of an input -/

-- With one bit per vertex pair, the graph of the adjacency bits is the graph of the edge list
-- read from them.
private theorem toGraph_eq {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    toGraph n bits = edgeGraph n (edgesOfBits n bits) := by
  ext x y
  simp only [toGraph, edgeGraph, SimpleGraph.fromRel_adj]
  have hsymm : adjBits n bits y x = adjBits n bits x y := by
    rw [adjBits, adjBits, min_comm, max_comm]
  constructor
  · rintro ⟨hne, hadj⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inl ((mem_edges hb h y.isLt).mpr hadj)
    · exact Or.inr ((mem_edges hb h x.isLt).mpr (hsymm.trans hadj))
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, (mem_edges hb (edge_increasing h).1 y.isLt).mp h⟩
    · exact ⟨hne, hsymm.symm.trans ((mem_edges hb (edge_increasing h).1 x.isLt).mp h)⟩

-- An independent set of exactly `k` vertices exists when one of at least `k` vertices does.
private theorem exists_nIndepSet_iff {N k : ℕ} {G : SimpleGraph (Fin N)} :
    (∃ s, G.IsNIndepSet k s) ↔
      ∃ s : Finset (Fin N), k ≤ s.card ∧ G.IsIndepSet (s : Set (Fin N)) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.card_eq.ge, hs.isIndepSet⟩
  · rintro ⟨s, hk, hs⟩
    obtain ⟨t, hts, htk⟩ := Finset.exists_subset_card_eq hk
    exact ⟨t, ⟨Set.Pairwise.mono (Finset.coe_subset.mpr hts) hs, htk⟩⟩

/-! ### The reduction on bit strings -/

-- The new instance, read from the converter's tuple `(n, es, k, c)`: `n + 2m + 1` vertices, the
-- subdivided edges, and the bound `k + m + 1`, where `m` is the number of edges.
private def poljak (q : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : TriangleFreeIndependentSetInstance :=
  (q.1 + 2 * q.2.1.length + 1, subdivide q.1 q.2.1, q.2.2.1 + q.2.1.length + 1)

-- The image of every input the converter rejects: no vertices and bound one.
private def noInstance : TriangleFreeIndependentSetInstance := (0, [], 1)

-- `cliqueToDensest` turns the adjacency bits of an input into the tuple of the vertex count, the
-- edges as pairs `(u, v)` with `u < v < n`, the target size and a threshold, or into the empty
-- string when the input is malformed. The new instance is a raw polynomial-time map of that tuple
-- (`polyRaw_poljak`), and an input that the converter rejects goes to `noInstance`.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim noInstance
    poljak)

-- The decision on the new instance of a well-formed input.
private theorem target_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    independentSetBannerFreeDec (bitEncode (poljak (n, edgesOfBits n bits, k, k.choose 2))) =
      true ↔ ∃ s, (toGraph n bits).IsNIndepSet k s := by
  have hes : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
  have hfeas : TriangleFreeIndependentSetFeasible (poljak (n, edgesOfBits n bits, k, k.choose 2))
      ↔ ∃ s : Finset (Fin n), k ≤ s.card ∧
        (edgeGraph n (edgesOfBits n bits)).IsIndepSet (s : Set (Fin n)) :=
    feasible_iff hes k
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [toGraph_eq hb, exists_nIndepSet_iff, ← hfeas]
  refine ⟨fun h => h.2, fun h => ⟨⟨⟨subdivide_nodup hes, subdivide_wf hes⟩, not_banner hes,
    Nat.succ_pos _, ?_⟩, h⟩⟩
  obtain ⟨s, hk, -⟩ := h
  have hs := s.card_le_univ
  rw [Fintype.card_fin] at hs
  change s.card ≤ n + 2 * (edgesOfBits n bits).length + 1 at hs
  change k + (edgesOfBits n bits).length + 1 ≤ s.card at hk
  change k + (edgesOfBits n bits).length + 1 ≤ n + 2 * (edgesOfBits n bits).length + 1
  omega

private theorem reduce_correct (x : List Bool) :
    indSetDec x = independentSetBannerFreeDec (reduce x) := by
  have hno : independentSetBannerFreeDec (bitEncode noInstance) = false := by
    simp [independentSetBannerFreeDec, bitDecode_bitEncode, noInstance, WellFormed]
  have hnil : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) [] = none := rfl
  unfold reduce cliqueToDensest indSetDec
  cases hx : decodeKG x with
  | none =>
    rw [kgDec_of_decodeKG_eq_none hx, hnil]
    exact hno.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [decodeKG_eq_some_iff.mp hx, Bool.eq_iff_iff, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ↓reduceIte, bitDecode_bitEncode, Option.elim_some]
      exact (target_iff hb).symm
    · simp only [hb, false_and, ↓reduceIte, hnil, Option.elim_none, hno, Bool.false_eq_true]

private theorem polyRaw_poljak : PolyRaw poljak := by
  have hn : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.1) := PolyRaw.fst
  have hes : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.2.2.1) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hm : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.2.1.length) := hes.comp PolyRaw.length
  -- The three edges of a block, from the input tuple and an indexed edge.
  have hj : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have ha : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      r.1.1 + 2 * r.2.2) :=
    (PolyRaw.natAdd (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.natAdd hj hj)).congr fun r => by ring
  have hb : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      r.1.1 + 2 * r.2.2 + 1) := ha.comp PolyRaw.succ
  have hu : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst
  have hv : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.2) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd
  have h3 : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      [(r.1.1 + 2 * r.2.2 + 1, r.2.1.2)]) :=
    PolyRaw.singleton (PolyRaw.pair hb hv)
  have h2 : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      [(r.1.1 + 2 * r.2.2, r.1.1 + 2 * r.2.2 + 1), (r.1.1 + 2 * r.2.2 + 1, r.2.1.2)]) :=
    PolyRaw.cons (PolyRaw.pair ha hb) h3
  have h1 : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      [(r.2.1.1, r.1.1 + 2 * r.2.2), (r.1.1 + 2 * r.2.2, r.1.1 + 2 * r.2.2 + 1),
        (r.1.1 + 2 * r.2.2 + 1, r.2.1.2)]) :=
    PolyRaw.cons (PolyRaw.pair hu ha) h2
  have hblock : PolyRaw (fun r : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      block r.1.1 r.2) := h1.congr fun _ => rfl
  -- The flat map over the indexed edges; the type arguments are given to keep unification cheap.
  have hsub : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => subdivide q.1 q.2.1) :=
    (PolyRaw.listFlatMapIdx (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (δ := ℕ × ℕ) (β := ℕ × ℕ)
      (h := fun q => q.2.1) (f := fun q p => block q.1 p) hes hblock).congr fun _ => rfl
  have hN : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.1 + 2 * q.2.1.length + 1) :=
    ((PolyRaw.natAdd hn (PolyRaw.natAdd hm hm)).comp PolyRaw.succ).congr fun q => by ring
  have hK : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ => q.2.2.1 + q.2.1.length + 1) :=
    (PolyRaw.natAdd hk hm).comp PolyRaw.succ
  have h : PolyRaw (fun q : ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
      ((q.1 + 2 * q.2.1.length + 1, subdivide q.1 q.2.1, q.2.2.1 + q.2.1.length + 1) :
        ℕ × List (ℕ × ℕ) × ℕ)) :=
    PolyRaw.pair hN (PolyRaw.pair hsub hK)
  exact h.congr fun _ => rfl

private theorem isPolyTime_reduce : IsPolyTime reduce :=
  (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
    (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
      polyRaw_poljak noInstance)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **INDEPENDENT SET reduces to INDEPENDENT SET on `P`-free (banner-free) graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_814, P-free, where P is
the banner), Independent set is NP-complete, citing Alekseev, and Alekseev and Lozin, Augmenting
graphs for independent sets; the construction replacing every edge by a path of three edges, which
raises the stability number by the number of edges, is Poljak (1974), p. 308. -/
public theorem indSetDec_polyManyOneRed_independentSetBannerFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.indSetDec independentSetBannerFreeDec :=
  ⟨reduce, isPolyTime_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
