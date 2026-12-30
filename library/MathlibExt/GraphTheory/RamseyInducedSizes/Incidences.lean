/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Incidences between finite vertex sets

Incidences are counted as ordered pairs, including both orders when the two sets coincide.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The number of ordered pairs `(a,b) ∈ A × B` satisfying relation `r`. -/
@[expose] public def entries {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (A B : Finset V) : ℕ := (Rel.interedges r A B).card

/-- Sum the numbers of incident vertices in `B` over the first endpoint in `A`. -/
public theorem entries_eq_sum {V : Type*} (r : V → V → Prop) [DecidableRel r] (A B : Finset V) :
    entries r A B = ∑ a ∈ A, (B.filter (r a)).card := by
  simp only [entries, Rel.interedges, card_filter, sum_product]

/-- Incidence counts in a symmetric relation are unchanged by interchanging the sets. -/
public theorem entries_swap {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (hs : ∀ ⦃a b⦄, r a b → r b a) (A B : Finset V) : entries r A B = entries r B A :=
  @Rel.card_interedges_comm V r _ ⟨fun _ _ hab => hs hab⟩ A B

/-- If the sum of nonnegative integer weights over `A` is at most half of `t * A.card` for
`t > 0`, at least half the elements have weight strictly below `t`. -/
public theorem half_le_card_light {V : Type*} (A : Finset V) (w : V → ℕ) {t : ℝ} (ht : 0 < t)
    (hs : (∑ a ∈ A, (w a : ℝ)) ≤ t / 2 * A.card) :
    (A.card : ℝ) ≤ 2 * ((A.filter fun a => (w a : ℝ) < t).card : ℝ) := by
  let B := A.filter fun a => ¬ (w a : ℝ) < t
  have hmass : (B.card : ℝ) * t ≤ t / 2 * A.card := by
    calc
      _ = ∑ _a ∈ B, t := by simp
      _ ≤ ∑ a ∈ B, (w a : ℝ) := sum_le_sum fun a ha => le_of_not_gt (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ A, (w a : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun a _ _ => Nat.cast_nonneg _
      _ ≤ _ := hs
  have hcount := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_filter_add_card_filter_not (s := A)
    (fun a => (w a : ℝ) < t))
  change (((A.filter fun a => (w a : ℝ) < t).card + B.card : ℕ) : ℝ) = _ at hcount
  rw [Nat.cast_add] at hcount
  have hB : (B.card : ℝ) ≤ A.card / 2 := by
    apply le_of_mul_le_mul_right (a := t) _ ht
    linarith only [hmass]
  linarith only [hB, hcount]

/-- Splitting the first set into disjoint parts adds the corresponding incidence counts. -/
public theorem entries_union_left {V : Type*} [DecidableEq V] (r : V → V → Prop) [DecidableRel r]
    {A B : Finset V} (hd : Disjoint A B) (C : Finset V) :
    entries r (A ∪ B) C = entries r A C + entries r B C := by
  simp only [entries_eq_sum, sum_union hd]

/-- If a symmetric relation has bounded internal density on `A` and every vertex in a disjoint
batch `S` of size `m` has at most `A.card / q` neighbours in `A`, adding that batch preserves
the same density inequality with the within-batch error `q * m * (A ∪ S).card`. -/
public theorem entries_adjoin_batch {V : Type*} [DecidableEq V] (r : V → V → Prop) [DecidableRel r]
    (hs : ∀ ⦃a b⦄, r a b → r b a) (A S : Finset V) (hd : Disjoint A S) (q m : ℕ)
    (hSm : S.card = m) (hA : q * entries r A A ≤ A.card ^ 2 + q * m * A.card)
    (hS : ∀ v ∈ S, q * (A.filter (r v)).card ≤ A.card) :
    q * entries r (A ∪ S) (A ∪ S) ≤ (A ∪ S).card ^ 2 + q * m * (A ∪ S).card := by
  have hcross : q * entries r S A ≤ S.card * A.card := by
    rw [entries_eq_sum, mul_sum]
    calc
      _ ≤ ∑ _v ∈ S, A.card := sum_le_sum hS
      _ = _ := by simp
  have hself : q * entries r S S ≤ q * (S.card * S.card) :=
    Nat.mul_le_mul_left q (Rel.card_interedges_le_mul r S S)
  rw [entries_union_left r hd, entries_swap r hs A (A ∪ S), entries_union_left r hd,
    entries_swap r hs S (A ∪ S), entries_union_left r hd, entries_swap r hs A S,
    card_union_of_disjoint hd]
  rw [← hSm] at hA ⊢
  nlinarith only [hA, hcross, hself]

end MathlibExt.GraphTheory.RamseyInducedSizes
