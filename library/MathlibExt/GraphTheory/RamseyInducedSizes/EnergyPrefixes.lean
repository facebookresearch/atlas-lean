/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordering a centered vector population with bounded prefix energy

The unused vectors sum to the negative of the current prefix sum. One of them therefore has a
nonpositive scalar product with that prefix. Adding it increases squared norm by at most the
largest squared norm of one vector. The same ordering controls every prefix.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem favorable_unused {V X : Type*} [DecidableEq V] (P T : Finset V) (M : Finset X)
    (w : V → X → ℝ) (hs : T ⊆ P) (ht : T.card < P.card) (hc : ∀ x ∈ M, ∑ v ∈ P, w v x = 0) :
    ∃ v ∈ P \ T, (∑ x ∈ M, (∑ a ∈ T, w a x) * w v x) ≤ 0 := by
  let q x := ∑ a ∈ T, w a x
  have hsum : (∑ v ∈ P \ T, ∑ x ∈ M, q x * w v x) ≤ 0 := by
    rw [sum_comm]
    apply sum_nonpos
    intro x hx
    rw [← mul_sum]
    have h := sum_sdiff (f := fun a => w a x) hs
    rw [hc x hx] at h
    have hval : ∑ v ∈ P \ T, w v x = -q x := eq_neg_of_add_eq_zero_left h
    rw [hval, mul_neg, neg_nonpos]
    exact mul_self_nonneg _
  have hne : (P \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hs]; omega)
  exact exists_le_of_sum_le (g := fun _ => 0) hne (by simpa only [sum_const_zero] using hsum)

/-- For a finite population of vectors indexed by `P`, with zero total on every coordinate
in `M` and squared norm at most `B`, there are nested prefixes of every size `i ≤ |P|`, each
of squared norm at most `i B`. Consecutive prefixes differ by inserting one unused member. -/
public theorem exists_energy_prefixes {V X : Type*} [DecidableEq V] (P : Finset V) (M : Finset X)
    (w : V → X → ℝ) (B : ℝ) (htot : ∀ x ∈ M, ∑ v ∈ P, w v x = 0)
    (hB : ∀ v ∈ P, ∑ x ∈ M, w v x ^ 2 ≤ B) :
    ∃ A : ℕ → Finset V, A 0 = ∅ ∧ A P.card = P ∧
      (∀ i ≤ P.card, A i ⊆ P ∧ (A i).card = i ∧
        ∑ x ∈ M, (∑ v ∈ A i, w v x) ^ 2 ≤ i * B) ∧
      ∀ i < P.card, ∃ v ∈ P \ A i, A (i + 1) = insert v (A i) := by
  classical
  let adv (T : Finset V) := if h : T ⊆ P ∧ T.card < P.card then
    insert (favorable_unused P T M w h.1 h.2 htot).choose T else T
  let A := Nat.rec (motive := fun _ => Finset V) ∅ (fun _ T => adv T)
  have hstep' (i : ℕ) (hs : A i ⊆ P) (hc : (A i).card < P.card) :
      ∃ v ∈ P \ A i, A (i+1) = insert v (A i) ∧ ∑ x ∈ M, (∑ t ∈ A i, w t x)*w v x ≤ 0 := by
    let h := favorable_unused P (A i) M w hs hc htot
    refine ⟨h.choose,h.choose_spec.1,?_,h.choose_spec.2⟩
    change adv (A i) = _
    rw [show adv (A i) = _ from dite_eq_left (And.intro hs hc)]
  have hA (i : ℕ) (hi : i ≤ P.card) : A i ⊆ P ∧ (A i).card = i ∧
      ∑ x ∈ M, (∑ v ∈ A i, w v x)^2 ≤ i*B := by
    induction i with
    | zero => simp [A]
    | succ i ih =>
      obtain ⟨hsub,hcard,heng⟩ := ih (by omega)
      obtain ⟨v,hv,hnew,hprod⟩ := hstep' i hsub (by omega)
      obtain ⟨hvp,hvn⟩ := mem_sdiff.mp hv
      rw [hnew]
      refine ⟨insert_subset hvp hsub, by rw [card_insert_of_notMem hvn,hcard], ?_⟩
      simp only [sum_insert hvn, add_sq, sum_add_distrib, mul_assoc, ← mul_sum, Nat.cast_succ]
      have hprod' : ∑ x ∈ M, w v x * (∑ t ∈ A i, w t x) ≤ 0 := by
        simpa only [mul_comm] using hprod
      linarith only [hB v hvp,hprod',heng]
  refine ⟨A,rfl,eq_of_subset_of_card_le (hA _ le_rfl).1 (hA _ le_rfl).2.1.ge,hA,?_⟩
  intro i hi
  obtain ⟨hsub,hcard,_⟩ := hA i hi.le
  obtain ⟨v,hv,he,_⟩ := hstep' i hsub (by omega)
  exact ⟨v,hv,he⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
