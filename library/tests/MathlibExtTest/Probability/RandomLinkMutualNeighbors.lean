/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomLinkMutualNeighbors
import Mathlib.Tactic.NormNum

/-! # Mutual nearest neighbors on four labels -/

open Finset
open MathlibExt.Probability.RandomLinkMutualNeighbors
namespace MathlibExtTest.RandomLinkMutualNeighbors

private abbrev E := Finset ℕ
private abbrev F := Finset E
private def es : List E := [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
private def prepend (e : E) : List E ↪ List E :=
  ⟨List.cons e, fun _ _ h ↦ (List.cons.inj h).2⟩

private lemma prepend_apply (e : E) (l : List E) : prepend e l = e :: l := rfl

private def permute : ℕ → F → Finset (List E)
  | 0, _ => {[]}
  | k + 1, s =>
    s.disjiUnion (fun e ↦ (permute k (s.erase e)).map (prepend e)) (by
      intro e _ f _ ne
      apply Finset.disjoint_left.mpr
      intro l he hf
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨b, _, eq⟩ := Finset.mem_map.mp hf
      exact ne (List.cons.inj eq).1.symm)
private def orders := permute 6 es.toFinset

private lemma mem_permute (s : F) (l : List E) :
    l ∈ permute s.card s ↔ l.Nodup ∧ l.toFinset = s := by
  induction l generalizing s with
  | nil =>
    cases eq : s.card with
    | zero => obtain rfl := card_eq_zero.mp eq; simp [permute]
    | succ k =>
      rw [permute]
      erw [Finset.disjiUnion_eq_biUnion s (fun a ↦ (permute k (s.erase a)).map (prepend a))]
      simp [prepend_apply, eq_comm]
      exact (card_pos.mp (by omega : 0 < s.card)).ne_empty
  | cons e l ih =>
    cases eq : s.card with
    | zero => obtain rfl := card_eq_zero.mp eq; simp [permute]
    | succ k =>
      rw [permute]
      erw [Finset.disjiUnion_eq_biUnion s (fun a ↦ (permute k (s.erase a)).map (prepend a))]
      simp only [mem_biUnion, Finset.mem_map, prepend_apply, List.cons.injEq,
        List.nodup_cons, List.toFinset_cons]
      constructor
      · rintro ⟨a, ha, v, hv, rfl, rfl⟩
        have sz : (s.erase a).card = k := by rw [card_erase_of_mem ha]; omega
        rw [← sz, ih] at hv; obtain ⟨nd, hl⟩ := hv
        refine ⟨⟨fun hm ↦ ?_, nd⟩, by rw [hl, insert_erase ha]⟩
        have h := List.mem_toFinset.mpr hm; rw [hl] at h; exact notMem_erase _ _ h
      · rintro ⟨⟨no, nd⟩, rfl⟩
        have h : e ∉ l.toFinset := by simpa using no
        rw [card_insert_of_notMem h] at eq
        refine ⟨e, mem_insert_self .., l, ?_, rfl, rfl⟩
        rw [erase_insert h, ← Nat.succ.inj eq, ih]; exact ⟨nd, rfl⟩

private lemma full : orders = edgeOrders 4 := by
  have sz : es.toFinset = (range 4).powersetCard 2 := by decide +kernel
  have k : es.toFinset.card = 6 := by decide +kernel
  ext l; rw [orders, ← k, mem_permute, mem_edgeOrders, sz]

-- Test the first choice at *both* endpoints with the actual shared edge order.
private def mutualEdges (l : List E) := es.toFinset.filter (fun e ↦ ∀ x ∈ e, firstEdge l x = some e)
private lemma meaning (o : ↥(edgeOrders 4)) : mutualEdges o.val = reciprocal o.val := by
  have h : o.val ∈ orders := by rw [full]; exact o.2
  have k : es.toFinset.card = 6 := by decide +kernel
  rw [orders, ← k, mem_permute] at h
  ext e; rw [reciprocal_iff]; simp only [mutualEdges, mem_filter, ← h.2, List.mem_toFinset]

private def countSize (c : ℕ) := (orders.filter (fun l ↦ (mutualEdges l).card = c)).card
private def countSet (m : F) := (orders.filter (fun l ↦ mutualEdges l = m)).card

-- Enumerate the auxiliary matchings independently as three disjoint edges on six labels.
private def matchings := ((range 6).powersetCard 2).powersetCard 3 |>.filter
  (fun m ↦ ∀ x ∈ range 6, (m.filter (fun e ↦ x ∈ e)).card = 1)

private lemma full_auxiliary : matchings = auxiliary 4 := by
  ext m
  rw [mem_auxiliary]
  change m ∈ matchings ↔ (∀ e ∈ m, e ⊆ range 6 ∧ e.card = 2) ∧
    (m : Set E).PairwiseDisjoint id ∧ m.biUnion id = range 6
  rw [matchings, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, _⟩, degree⟩
    refine ⟨fun e h ↦ mem_powersetCard.mp (sub h), ?_, ?_⟩
    · intro e he f hf ne
      apply Finset.disjoint_left.mpr
      intro x xe xf
      obtain ⟨a, ha⟩ := card_eq_one.mp (degree x ((mem_powersetCard.mp (sub he)).1 xe))
      have eq (b) (hb : b ∈ m) (xb : x ∈ b) : b = a := by
        have z : b ∈ m.filter (fun f ↦ x ∈ f) := mem_filter.mpr ⟨hb, xb⟩
        rw [ha] at z
        exact mem_singleton.mp z
      exact ne ((eq e he xe).trans (eq f hf xf).symm)
    · ext x
      constructor
      · intro h; obtain ⟨e, he, xe⟩ := mem_biUnion.mp h
        exact (mem_powersetCard.mp (sub he)).1 xe
      · intro hx; have pos : 0 < (m.filter (fun e ↦ x ∈ e)).card := by rw [degree x hx]; decide
        obtain ⟨e, he⟩ := card_pos.mp pos
        exact mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨sub, d, v⟩
    have sz := card_biUnion d
    rw [v, card_range] at sz
    simp only [id_eq] at sz
    rw [sum_congr rfl (g := fun _ ↦ 2) (fun e he ↦ (sub e he).2), sum_const, nsmul_eq_mul] at sz
    change 6 = m.card * 2 at sz
    refine ⟨⟨fun e he ↦ mem_powersetCard.mpr (sub e he), by omega⟩, ?_⟩
    intro x hx
    rw [← v] at hx; obtain ⟨e, he, xe⟩ := mem_biUnion.mp hx
    apply card_eq_one.mpr; refine ⟨e, ?_⟩; ext f; rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hf, xf⟩; by_contra ne; exact Finset.disjoint_left.mp (d hf he ne) xf xe
    · rintro rfl; exact ⟨he, xe⟩

private def realPairs (p : F) := p.filter (· ⊆ range 4)
private def auxCount (m : F) := (matchings.filter (fun p ↦ realPairs p = m)).card

example : orders.card = 720 ∧ matchings.card = 15 := by decide +kernel
example : countSize 1 = 576 ∧ countSize 2 = 144 := by decide +kernel
example : countSet {{0, 1}} = 96 ∧ countSet {{0, 1}, {2, 3}} = 48 := by decide +kernel
example : auxCount {{0, 1}} = 2 ∧ auxCount {{0, 1}, {2, 3}} = 1 := by decide +kernel

-- Every labeled pattern, not just the component-count histogram, agrees. Infeasible
-- patterns have count zero on both sides. All 64 subsets are tested.
example : ∀ m ∈ es.toFinset.powerset, countSet m = 48 * auxCount m := by decide +kernel

-- Independent checks via the general formulas.
example : probability (fun o ↦ (graph (by decide : 2 ≤ 4) o).Connected) = 4 / 5 := by
  rw [connectivity]; norm_num [Nat.factorial, Nat.doubleFactorial]
example : expectation (fun o : ↥(edgeOrders 4) ↦
    (Nat.card (graph (by decide : 2 ≤ 4) o).ConnectedComponent : ℝ)) = 6 / 5 := by
  rw [component_mean]; norm_num
example : expectation (fun o : ↥(edgeOrders 4) ↦
    ((Nat.card (graph (by decide : 2 ≤ 4) o).ConnectedComponent : ℝ) - 6 / 5) ^ 2) = 4 / 25 := by
  have h := component_variance (by decide : 4 ≤ 4)
  norm_num at h ⊢
  exact h

end MathlibExtTest.RandomLinkMutualNeighbors
