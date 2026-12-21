/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

private def scanTo {I : Type*} (defaultBit : Bool) : List I → DecisionTree I
  | [] => .leaf defaultBit
  | i :: rest => .node i (.leaf true) (scanTo defaultBit rest)
private lemma scanTo_spec {I : Type*} [DecidableEq I] (l : List I) (b : Bool) (x : I → Bool) :
    (scanTo b l).eval x = (l.any x || b) ∧ (scanTo b l).queried x ⊆ l.toFinset := by
  induction l with
  | nil => simp [scanTo,eval,queried]
  | cons i l h =>
    cases e : x i
    · have sub := insert_subset_insert i h.2
      simp [scanTo,eval,queried,e,h.1,sub]
    · simp [scanTo,eval,queried,e]
private lemma agree_run {I : Type*} [DecidableEq I] (T : DecisionTree I) (x y : I → Bool)
    (agree : ∀ i ∈ T.queried x, y i = x i) : T.eval y = T.eval x := by
  induction T with
  | leaf _ => rfl
  | node i t f ht hf =>
    have a := agree i (by simp [queried]); simp only [eval,a]; cases h : x i
    · exact hf fun j mem => agree j (by simp [queried,h,mem])
    · exact ht fun j mem => agree j (by simp [queried,h,mem])
private lemma zeroOn {n : ℕ} (p : ℝ) (J : Finset (Fin n)) :
    expect (bernoulliWeight p) (fun x => if ∀ i ∈ J, x i = false then 1 else 0) = (1-p)^J.card := by
  classical
  let g (i : Fin n) (b : Bool) : ℝ := if i ∈ J ∧ b=true then 0 else bernoulliWeight p i b
  have eq (x : Fin n → Bool) : weight (bernoulliWeight p) x *
      (if ∀ i ∈ J, x i=false then 1 else 0) =
      ∏ i, g i (x i) := by
    by_cases h : ∀ i ∈ J, x i=false
    · rw [ite_eq_left h,mul_one]; apply prod_congr rfl; intro i _
      by_cases mem : i ∈ J <;> simp [g,mem,h]
    · obtain ⟨i,hh⟩ := not_forall.mp h; obtain ⟨mem,dif⟩ := not_imp.mp hh
      have v : x i=true := Bool.eq_true_of_not_eq_false dif
      rw [ite_eq_right h,mul_zero,prod_eq_zero (mem_univ i) (by simp [g,mem,v])]
  rw [expect]; simp_rw [eq]; rw [← Fintype.prod_sum]
  have one (i : Fin n) : (∑ b, g i b) = if i ∈ J then 1-p else 1 := by
    by_cases h : i ∈ J <;> simp [g,h,bernoulliWeight]
  simp_rw [one]; rw [← prod_filter]; simp

/-- **Minimum prediction error for disjunction with a query budget.**
Take $n$ independent Boolean inputs, each true with probability $p\in[0,1]$, and allow at
most $d\le n$ distinct bit queries on every input. Over deterministic adaptive trees, the
least probability of incorrectly predicting whether any bit is true is
$\min\{(1-p)^n,(1-p)^d-(1-p)^n\}$. It is attained by scanning $d$ prescribed bits and
choosing the better constant answer if all are false. Repeating a query gives no extra
information. In particular a predictor confined to $d$ fixed coordinates cannot do better.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 10.45, p. 305, describes failure of approximation by small juntas
for OR at its critical bias; Example 8.65, p. 231, states the optimal exact evaluation cost.
The finite minimum prediction error for bounded adaptive queries at each bias, including
endpoints, is proved here. -/
theorem disjunction_query_risk {n d : ℕ} (hd : d ≤ n) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let budget := fun T : DecisionTree (Fin n) => ∀ x, (T.queried x).card ≤ d
    let risk := fun T : DecisionTree (Fin n) => expect (bernoulliWeight p) (fun x =>
      if T.eval x ≠ decide (∃ i, x i = true) then (1:ℝ) else 0)
    let a := (1-p)^n
    let b := (1-p)^d-a
    (∀ T, budget T → min a b ≤ risk T) ∧ ∃ T, budget T ∧ risk T = min a b := by
  classical
  intro budget risk a b
  let z : Fin n → Bool := fun _ => false
  let A (x : Fin n → Bool) : ℝ := if ∀ i ∈ (univ : Finset (Fin n)), x i=false then 1 else 0
  let B (J : Finset (Fin n)) (x : Fin n → Bool) : ℝ := if ∀ i ∈ J, x i=false then 1 else 0
  let loss (T : DecisionTree (Fin n)) (x : Fin n → Bool) : ℝ :=
    if T.eval x ≠ decide (∃ i, x i=true) then 1 else 0
  let μ : Fin n → Bool → ℝ := bernoulliWeight p
  have ok := bernoulliWeight_isProbWeight (E := Fin n) hp.1 hp.2
  have pa : expect μ A = a := by simpa [μ,A,a] using zeroOn p (univ : Finset (Fin n))
  have pb J : expect μ (B J) = (1-p)^J.card := zeroOn p J
  constructor
  · intro T valid; let J := T.queried z
    have force x (h : ∀ i ∈ J, x i=false) : T.eval x = T.eval z := agree_run T z x h
    cases ans : T.eval z
    · have dom (x : Fin n → Bool) : B J x - A x ≤ loss T x := by
        dsimp [A,B,loss]; split_ifs <;> simp_all
      have le := expect_mono ok dom; rw [expect_sub,pb,pa] at le
      have ord := pow_le_pow_of_le_one (sub_nonneg.mpr hp.2)
        (by linarith [hp.1] : 1-p ≤ 1) (valid z)
      exact (min_le_right a b).trans (by dsimp only [b]; linarith)
    · have dom (x : Fin n → Bool) : A x ≤ loss T x := by
        dsimp [A,loss]; split_ifs <;> simp_all
      exact (min_le_left a b).trans (pa ▸ expect_mono ok dom)
  · obtain ⟨J,_,card⟩ := exists_subset_card_eq
      (show d ≤ (univ : Finset (Fin n)).card by simpa using hd)
    let defaultBit := decide (a ≤ b); let T := scanTo defaultBit J.toList
    have bgt (x) := card_le_card (scanTo_spec J.toList defaultBit x).2
    refine ⟨T,fun x => (bgt x).trans (by simp [card]),?_⟩
    have ev x : T.eval x = (decide (∃ i ∈ J, x i=true) || defaultBit) := by
      rw [(scanTo_spec J.toList defaultBit x).1]
      have e : J.toList.any x = decide (∃ i ∈ J, x i=true) := by
        apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true]
      rw [e]
    by_cases choose : a ≤ b
    · have eq (x : Fin n → Bool) : loss T x = A x := by
        by_cases yes : ∃ i, x i=true
        · obtain ⟨i,hi⟩ := yes
          simp [loss,ev,defaultBit,choose,A,show ∃ i, x i=true from ⟨i,hi⟩]
        · have zero : ∀ i, x i = false := fun i => by cases e : x i <;> simp_all
          simp [loss,ev,defaultBit,choose,A,zero]
      change expect μ (loss T) = _; rw [funext eq]; exact pa.trans (min_eq_left choose).symm
    · have eq (x : Fin n → Bool) : loss T x = B J x - A x := by
        simp only [loss,ev,defaultBit,decide_eq_false choose,Bool.or_false,B,A]; split_ifs <;> grind
      change expect μ (loss T) = _; rw [show loss T = (fun x => B J x-A x) from funext eq,
        expect_sub,pb,pa,card,min_eq_right (le_of_not_ge choose)]

end StatMech.OSSS.DecisionTree
