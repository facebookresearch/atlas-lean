/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.DictatorTesting

open Finset
open scoped BigOperators

open Convexity

private def vote {k : ℕ} (x : Fin (2 * k + 1) → Bool) :=
  decide (k < (univ.filter (fun i => x i)).card)
private lemma more {k : ℕ} (x : Fin (2 * k + 1) → Bool) :
    k < (univ.filter (fun i => x i = vote x)).card := by
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
    (fun i => x i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at total
  by_cases h : k < (univ.filter fun i => x i).card <;> simp [vote,h]; omega

/-- **Two-query tests cannot separate odd majority from dictators.** Fix a nonadaptive tester
that queries a Boolean function at two inputs using a finitely supported random seed. If every
coordinate dictator has rejection probability zero, so does majority on any odd-sized subset of
the coordinates. The two queried inputs may coincide and need not be independent.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.6, p. 196, asks for perfect acceptance of odd majorities by
two-query tests with perfect dictator completeness. The nonadaptive finite-seed statement on
arbitrary odd coordinate subsets, allowing coincident queries, is proved here. -/
theorem two_query_accepts_majority {n k : ℕ} (idx : Fin (2 * k + 1) ↪ Fin n) {R : Type*}
    (μ : StdSimplex ℝ R) (x y : R → Fin n → Bool) (test : R → Bool → Bool → Bool) :
    let reject := fun (f : (Fin n → Bool) → Bool) => μ.weights.sum fun r w =>
      if test r (f (x r)) (f (y r)) then 0 else w
    (∀ i, reject (fun z => z i) = 0) →
      reject (fun z => decide (k < (univ.filter fun j => z (idx j)).card)) = 0 := by
  classical
  intro reject complete
  apply sum_eq_zero
  intro r hr
  let u := x r ∘ idx
  let v := y r ∘ idx
  let A := univ.filter fun j => u j = vote u
  let B := univ.filter fun j => v j = vote v
  obtain ⟨j,hj⟩ : (A ∩ B).Nonempty := by
    apply card_pos.mp
    have c := card_inter_add_card_union A B
    have le := card_le_univ (A ∪ B)
    rw [Fintype.card_fin] at le
    have a : k < A.card := more u
    have b : k < B.card := more v
    omega
  obtain ⟨hu,hv⟩ := mem_inter.mp hj
  have eqU := (mem_filter.mp hu).2
  have eqV := (mem_filter.mp hv).2
  change (if test r (vote u) (vote v) then 0 else μ.weights r) = 0
  rw [← eqU, ← eqV]
  let loss := fun s : R => if test s (x s (idx j)) (y s (idx j)) then 0 else μ.weights s
  have z : (∑ s ∈ μ.weights.support, loss s) = 0 := complete (idx j)
  have nn s : 0 ≤ loss s := by dsimp [loss]; split <;> simp [μ.weights_nonneg]
  exact le_antisymm ((single_le_sum (fun s _ => nn s) hr).trans_eq z) (nn r)

end MathlibExt.Complexity.DictatorTesting
