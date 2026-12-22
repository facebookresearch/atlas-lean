/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open StatMech

private def scan {E : Type*} : List E → DecisionTree E
  | [] => .leaf false
  | i :: rest => .node i (.leaf true) (scan rest)
private lemma scan_spec {E : Type*} [DecidableEq E] (l : List E) (x : ConfigSpace E) :
    (scan l).eval x = l.any x ∧
    ((scan l).queried x |>.filter fun i => x i).card = if l.any x then 1 else 0 := by
  induction l with
  | nil => simp [scan,eval,queried]
  | cons i l ih =>
    cases h : x i <;> simp [scan,eval,queried,h,ih,filter_insert,filter_singleton]

private lemma read_update {E : Type*} [DecidableEq E] (T : DecisionTree E) (x : ConfigSpace E)
    (j : E) (b : Bool) : j ∈ T.queried (Function.update x j b) ↔ j ∈ T.queried x := by
  induction T with
  | leaf => simp [queried]
  | node i L R ihL ihR =>
    by_cases e : i = j
    · subst i; simp [queried]
    · cases h : x i <;> simp [queried,Function.update_of_ne e,h,ihL,ihR]

private lemma true_query_mean {E : Type*} [DecidableEq E] [Fintype E] (T : DecisionTree E)
    (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    expect (bernoulliWeight p) (fun x => (((T.queried x).filter fun i => x i).card:ℝ)) =
      p * expect (bernoulliWeight p) (fun x => ((T.queried x).card:ℝ)) := by
  classical
  let ν : E → Bool → ℝ := bernoulliWeight p
  have ok : IsProbWeight ν := bernoulliWeight_isProbWeight h0 h1
  let hit j (x : ConfigSpace E) := if j ∈ T.queried x ∧ x j = true then (1:ℝ) else 0
  let saw j (x : ConfigSpace E) := if j ∈ T.queried x then (1:ℝ) else 0
  have single j : expect ν (hit j) = p * expect ν (saw j) := by
    rw [← expect_condMean ok j, ← expect_const_mul]; congr 1; funext x
    simp [condMean,hit,saw,setOpen,setClosed,read_update,ν,bernoulliWeight]
  have cast_hit x : (((T.queried x).filter fun i => x i).card:ℝ) = ∑ j, hit j x := by
    simp only [hit,sum_boole]; congr 2; ext i; simp
  have cast_saw x : ((T.queried x).card:ℝ) = ∑ j, saw j x := by simp [saw]
  have swap (a : E → ConfigSpace E → ℝ) : expect ν (fun x => ∑ j, a j x) = ∑ j, expect ν (a j) := by
    simp only [expect,mul_sum]; rw [sum_comm]
  change expect ν _ = p*expect ν _
  simp_rw [cast_hit,cast_saw,swap,single]; rw [mul_sum]

/-- **Optimal expected queries for Boolean disjunction.** Take $n$ independent input bits,
each true with probability $0<p\le1$. A deterministic binary decision tree must return
true exactly when some input bit is true. Count the distinct coordinates queried on the
input actually received. Every exact tree has expected count at least
$(1-(1-p)^n)/p$, and a tree that stops upon reading its first true bit attains this bound.
Repeated or unnecessary queries are permitted in the lower bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 8.65, p. 231, gives the optimal biased OR cost $(1-(1-p)^n)/p$;
Exercise 8.39(a), p. 242, asks for its calculation. The distinct-query lower bound with
repeated or unnecessary inspections allowed and attainment by first-true stopping, including
$p=1$, are proved here. -/
theorem optimal_disjunction_queries (n : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    let ν : Fin n → Bool → ℝ := bernoulliWeight p
    let solves := fun T : DecisionTree (Fin n) => ∀ x : ConfigSpace (Fin n),
      T.eval x = decide (∃ i, x i = true)
    let cost := fun T : DecisionTree (Fin n) => expect ν (fun x => ((T.queried x).card:ℝ))
    (∀ T, solves T → (1 - (1-p)^n)/p ≤ cost T) ∧
      ∃ T, solves T ∧ cost T = (1 - (1-p)^n)/p := by
  classical
  intro ν solves cost
  let z : ConfigSpace (Fin n) := fun _ => false
  let anybit (x : ConfigSpace (Fin n)) : ℝ := if x = z then 0 else 1
  have mass : expect ν anybit = 1 - (1-p)^n := by
    have e x : anybit x = 1 - (if x = z then (1:ℝ) else 0) := by simp [anybit]; split <;> norm_num
    rw [funext e,expect_sub,expect_one (bernoulliWeight_isProbWeight hp.le h1)]
    congr 1; simp [expect,mul_ite,weight,ν,bernoulliWeight,z]
  have any_eq (x : ConfigSpace (Fin n)) : (∃ i, x i = true) ↔ x ≠ z := by
    constructor
    · rintro ⟨i,hi⟩ rfl; simp [z] at hi
    · contrapose!; intro h; funext i; cases t : x i <;> simp_all [z]
  have ok : IsProbWeight ν := bernoulliWeight_isProbWeight hp.le h1
  constructor
  · intro T ht; apply (div_le_iff₀ hp).mpr; rw [mul_comm, ← mass]
    change expect ν anybit ≤ p*expect ν _
    rw [← true_query_mean T p hp.le h1]; apply expect_mono ok; intro x; dsimp only [anybit]; split
    · positivity
    · rename_i ne; have pos := (any_eq x).mpr ne
      have hit : ((T.queried x).filter fun i => x i).Nonempty := by
        by_contra nothit; have same := T.eval_eq_of_agree_on_queried x z (by
          intro i hi; cases h : x i
          · rfl
          · exact (nothit ⟨i,mem_filter.mpr ⟨hi,h⟩⟩).elim)
        rw [ht,ht] at same; simp [z,pos] at same
      exact_mod_cast card_pos.mpr hit
  · let l := (univ : Finset (Fin n)).toList
    have anyl (x : ConfigSpace (Fin n)) : l.any x = decide (∃ i, x i = true) := by
      apply Bool.eq_iff_iff.mpr; simp [l,List.any_eq_true]
    refine ⟨scan l,fun x => (scan_spec l x).1.trans (anyl x),?_⟩
    apply (eq_div_iff hp.ne').mpr; rw [mul_comm, ← mass]; change p*expect ν _ = _
    rw [← true_query_mean _ _ hp.le h1]; congr 1; funext x
    rw [(scan_spec l x).2,anyl]; by_cases h : x=z <;> simp [any_eq,h,anybit]

end StatMech.OSSS.DecisionTree
