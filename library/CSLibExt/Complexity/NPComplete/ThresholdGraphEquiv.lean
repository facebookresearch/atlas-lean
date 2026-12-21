/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThresholdNumberDefs
public import MathlibExt.Combinatorics.SimpleGraph.ThresholdGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The two weight representations of a threshold graph

A separating gap between nonedge sums and the clique cutoff makes the pairwise inequality
strict. In the other direction, peel vertices and keep positive integral clique weights. On
reinsertion double the old weights and increase the doubled budget by one. A universal vertex
costs one; an isolated vertex costs the entire new budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdNumber

open Finset SimpleGraph

private lemma pair_representation {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : ThresholdNumber.IsThresholdGraph H) : H.IsThresholdGraph := by
  classical
  obtain ⟨a, b, ha⟩ := h
  let above := (univ : Finset (Fin n × Fin n)).image (fun p => a p.1 + a p.2)
  let cuts := insert (b + 1) (above.filter fun x => b < x)
  have nonempty : cuts.Nonempty := insert_nonempty ..
  let m := cuts.min' nonempty
  have gap : b < m := by
    have hm := cuts.min'_mem nonempty
    rcases mem_insert.mp hm with eq | hx
    · change b < cuts.min' nonempty; rw [eq]; linarith
    · exact (mem_filter.mp hx).2
  have bound (u v) (hs : b < a u + a v) : m ≤ a u + a v := by
    apply min'_le; apply mem_insert_of_mem; apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨(u, v), mem_univ _, rfl⟩, hs⟩
  refine ⟨fun v => -a v, -(b + m) / 2, fun u v huv => ?_⟩
  have pair := ha {u, v}
  rw [coe_pair, isClique_pair, imp_iff_right huv, sum_pair huv] at pair
  rw [pair]; constructor
  · intro hab; dsimp; linarith
  · intro hw; by_contra! hab; have := bound u v hab; dsimp at hw; linarith

private lemma clique_representation_on {V : Type*} (H : SimpleGraph V)
    (peel : ∀ S : Set V, S.Nonempty → ∃ x : S,
      (H.induce S).IsIsolated x ∨ (H.induce S).IsUniversal x)
    (S : Finset V) : ∃ (a : V → ℕ) (b : ℕ), (∀ x, 0 < a x) ∧
      ∀ U ⊆ S, H.IsClique (U : Set V) ↔ ∑ x ∈ U, a x ≤ b := by
  classical
  induction S using Finset.eraseInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ => 1, 0, fun _ => Nat.zero_lt_one, ?_⟩
      intro U sub; have := subset_empty.mp sub; subst U; simp
    obtain ⟨⟨v, hv⟩, side⟩ := peel S hs
    obtain ⟨a, b, pos, repr⟩ := ih v hv
    let B := 2 * b + 1
    let allAdj := (H.induce (S : Set V)).IsUniversal ⟨v, hv⟩
    let w (x : V) : ℕ := if x = v then (if allAdj then 1 else B) else 2 * a x
    have off (R : Finset V) (hvR : v ∉ R) : ∑ x ∈ R, w x = 2 * ∑ x ∈ R, a x := by
      rw [mul_sum]; apply sum_congr rfl; intro x hx
      exact ite_eq_right (show x ≠ v from fun e => hvR (e ▸ hx))
    refine ⟨w, B, ?_, ?_⟩
    · intro x; by_cases eq : x = v <;> by_cases k : allAdj <;> simp [w, B, eq, k, pos]
    · intro U hU
      by_cases vu : v ∈ U
      · let R := U.erase v
        have vR : v ∉ R := notMem_erase v U
        have sub : R ⊆ S.erase v := erase_subset_erase v hU
        have sum := sum_erase_add U w vu
        change (∑ x ∈ R, w x) + w v = _ at sum
        rw [off R vR] at sum
        have ins : insert v R = U := insert_erase vu
        have cl : H.IsClique (U : Set V) ↔ H.IsClique (R : Set V) ∧ ∀ x ∈ R, H.Adj v x := by
          rw [← ins, coe_insert]; exact isClique_insert_of_notMem vR
        by_cases k : allAdj
        · have yes (x) (hx : x ∈ R) : H.Adj v x := by
            have ne : (⟨v, hv⟩ : S) ≠ ⟨x, (mem_erase.mp (sub hx)).2⟩ :=
              fun eq => (mem_erase.mp hx).1 (congrArg Subtype.val eq).symm
            exact k ne
          rw [cl, and_iff_left yes, repr R sub]
          rw [show w v = 1 by simp [w, k]] at sum
          dsimp only [B]; omega
        · have iso := side.resolve_right k
          have no (x) (hx : x ∈ R) : ¬ H.Adj v x := iso ⟨x, (mem_erase.mp (sub hx)).2⟩
          rw [show w v = B by simp [w, k]] at sum
          rcases R.eq_empty_or_nonempty with emp | ⟨x, hx⟩
          · rw [emp, sum_empty, mul_zero, zero_add] at sum
            rw [cl, emp, ← sum]; simp
          · have gt := (pos x).trans_le (single_le_sum (s := R) (fun y _ => Nat.zero_le (a y)) hx)
            exact iff_of_false (fun h => no x hx ((cl.mp h).2 x hx)) (by omega)
      · have sub : U ⊆ S.erase v := fun x hx => mem_erase.mpr ⟨fun eq => vu (eq ▸ hx), hU hx⟩
        rw [repr U sub, off U vu]; dsimp [B]; omega

/-- **Equivalence of the clique-weight and pairwise threshold graph definitions.** On a finite
labelled graph, one upper bound on subset weights singles out precisely the cliques if and only
if a strict lower bound on pair sums singles out precisely the edges between distinct vertices.
The two representations may use different vertex weights and cutoffs.

Sources:
- M. C. Francis, A. Majumder and R. Mathew, *Bounding threshold dimension*,
  [§1, “Threshold graphs,” p. 2](https://arxiv.org/pdf/2202.12325v1#page=2), for the clique-weight
  definition of Chvátal and Hammer (1977) and the excluded induced subgraphs.
- P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold graphs*,
  [§1, (1.1), (1.4)–(1.5), p. 1](https://arxiv.org/pdf/0908.2448v1#page=1), for the pairwise
  definition and equivalent structural conditions. -/
public theorem isThresholdGraph_iff {n : ℕ} (H : SimpleGraph (Fin n)) :
    ThresholdNumber.IsThresholdGraph H ↔ H.IsThresholdGraph := by
  refine ⟨pair_representation, fun h => ?_⟩
  obtain ⟨a, b, _, ha⟩ := clique_representation_on H (H.isThresholdGraph_iff_peel.mp h) univ
  refine ⟨fun v => (a v : ℝ), (b : ℝ), fun S => ?_⟩
  rw [ha S (subset_univ S)]; push_cast; norm_cast

end MetaMathlibExt.Complexity.NPComplete.ThresholdNumber
