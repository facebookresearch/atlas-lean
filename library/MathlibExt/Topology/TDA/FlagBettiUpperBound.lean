/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagBettiCycleRank
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# The sharp upper bound for the first Betti number of a flag complex

A graph can be replaced by a triangle-free spanning subgraph without decreasing its first
rational flag Betti number. For a disconnected triangle-free graph, apply Mantel's theorem in
each component, retaining the component correction in the cycle rank. Together with the
balanced bipartite equality, this computes the maximum on every positive number of vertices.

## References

* Mathlib, `Mathlib.Combinatorics.SimpleGraph.Extremal.Turan`,
  `SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.turanNumber_two`, for Mantel’s bound.
  The extremal flag Betti inequality is derived here from that bound on each component.

Related work: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
Entropy 24 (2022), 896, Proposition 3, p. 9. DOI 10.3390/e24070896.
-/

open SimpleGraph Finset

namespace MathlibExt.Topology.TDA

private lemma merge_parts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    turanNumber a 2 + turanNumber b 2 + 1 ≤ turanNumber (a + b) 2 := by
  simp only [turanNumber_two]
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    decide
  have hab : 2 ≤ a * b := by
    by_cases h₁ : a = 1
    · subst a
      simp_all
      omega
    · exact le_trans (by omega : 2 ≤ a) (Nat.le_mul_of_pos_right _ hb)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h1 := Nat.div_mul_le_self (a ^ 2) 4
  have h2 := Nat.div_mul_le_self (b ^ 2) 4
  nlinarith

private lemma sum_parts {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ)
    (hf : ∀ i, 0 < f i) :
    (∑ i ∈ s, turanNumber (f i) 2) + s.card ≤ turanNumber (∑ i ∈ s, f i) 2 + 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp
  | cons x s hx hs ih =>
    have hpos : 0 < ∑ i ∈ s, f i := Finset.sum_pos (fun i _ ↦ hf i) hs
    have hm := merge_parts (hf x) hpos
    rw [Finset.sum_cons, Finset.card_cons, Finset.sum_cons]
    omega

private lemma balanced_size (n : ℕ) : turanNumber n 2 = n / 2 * ((n + 1) / 2) := by
  rw [turanNumber_two]
  let k := n / 2
  rcases (show n = 2 * k ∨ n = 2 * k + 1 by dsimp [k]; omega) with h | h
  · have he : n ^ 2 = (k * k) * 4 := by rw [h]; ring
    rw [he, Nat.mul_div_cancel _ (by decide : 0 < 4)]
    rw [show (n + 1) / 2 = k by omega]
  · have he : n ^ 2 = (k * (k + 1)) * 4 + 1 := by rw [h]; ring
    rw [he, show (n + 1) / 2 = k + 1 by omega]
    change (k * (k + 1) * 4 + 1) / 4 = k * (k + 1)
    omega

private lemma component_mantel {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (ht : H.CliqueFree 3) :
    Nat.card H.edgeSet + Nat.card H.ConnectedComponent ≤ turanNumber (Fintype.card V) 2 + 1 := by
  classical
  let := Fintype.ofFinite H.ConnectedComponent
  let f (c : H.ConnectedComponent) := c.supp.ncard
  have hpos (c : H.ConnectedComponent) : 0 < f c := by
    have : Nonempty c := ⟨⟨c.out, c.out_eq⟩⟩
    rw [show f c = Nat.card c from c.ncard_supp]
    exact Nat.card_pos
  have hc (c : H.ConnectedComponent) : c.toSimpleGraph.edgeSet.ncard ≤ turanNumber (f c) 2 := by
    have := Fintype.ofFinite c
    have cf : c.toSimpleGraph.CliqueFree 3 :=
      ht.comap (SimpleGraph.Embedding.induce c.supp).isContained
    have hh := cf.card_edgeFinset_le (r := 2)
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hh
    change Nat.card c.toSimpleGraph.edgeSet ≤ _
    simpa only [f, c.ncard_supp, Nat.card_eq_fintype_card] using hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hc c)
  rw [H.sum_connectedComponent_ncard_edgeSet] at hsum
  have hb := sum_parts (Finset.univ : Finset H.ConnectedComponent) Finset.univ_nonempty f hpos
  rw [show (∑ c : H.ConnectedComponent, f c) = Nat.card V from H.sum_connectedComponent_ncard_supp,
    Nat.card_eq_fintype_card, Finset.card_univ, ← Nat.card_eq_fintype_card] at hb
  change Nat.card H.edgeSet ≤ _ at hsum
  omega

/-- **Upper bound for the first Betti number of a flag complex on a fixed number of vertices.**
For every finite simple graph on $n\ge1$ vertices, the first rational Betti number of its
clique complex is at most $\lfloor n/2\rfloor\lceil n/2\rceil-(n-1)$. The graph need not be
connected or triangle-free.

Source: Derived here from Mantel’s bound on each component, using Mathlib’s
`SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.turanNumber_two`, and from the
cycle-rank formula after deleting edges indexed by independent triangle-boundary rows.

Related work: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
Entropy 24 (2022), 896, Proposition 3, p. 9. DOI 10.3390/e24070896. -/
public theorem flagBettiOne_le_flagPairBound (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    flagBettiOne G ≤ flagPairBound n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨H, _, hfree, hle, _⟩ := exists_cliqueFree_three_flagBettiOne_ge G
  have hm := component_mantel H hfree
  rw [Fintype.card_fin, balanced_size] at hm
  apply hle.trans
  rw [flagBettiOne_of_cliqueFree_three H hfree, flagPairBound, ← Nat.cast_mul]
  omega

end MathlibExt.Topology.TDA
