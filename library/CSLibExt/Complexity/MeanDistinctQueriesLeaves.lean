/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open StatMech

private def trace {E : Type*} : DecisionTree E → ConfigSpace E → List Bool
  | .leaf _, _ => []
  | .node i l r,x => if x i then true :: trace l x else false :: trace r x
private def paths {E : Type*} : DecisionTree E → Finset (List Bool)
  | .leaf _ => {[]}
  | .node _ l r => (paths l).image (true :: ·) ∪ (paths r).image (false :: ·)
private lemma trace_mem {E : Type*} (T : DecisionTree E) (x : ConfigSpace E) :
    trace T x ∈ paths T := by
  induction T with
  | leaf => simp [paths,trace]
  | node i l r hl hr => cases h : x i <;> simp [paths,trace,h,hl,hr]

/-- **Structural leaf count of a bit-query tree.** Each output position counts as one leaf,
including positions carrying the same label or made unreachable by contradictory tests.
An internal query contributes the sum of the two subtree counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definitions 3.13–3.14, pp. 73–74, use the number of leaves as size for trees
without repeated path queries. Counting structural leaves even on inconsistent paths is the
convention used here. -/
def queryLeafCount {E : Type*} : DecisionTree E → ℕ
  | .leaf _ => 1
  | .node _ l r => queryLeafCount l + queryLeafCount r
private lemma cylinder {E : Type*} [DecidableEq E] (T : DecisionTree E) (x y : ConfigSpace E) :
    trace T y = trace T x ↔ ∀ i ∈ T.queried x, y i = x i := by
  induction T with
  | leaf => simp [trace,queried]
  | node i l r il ir => cases h : x i <;> cases h' : y i <;> simp [trace,queried,h,h',il,ir]
private lemma count_fiber {n} (T : DecisionTree (Fin n)) (x : ConfigSpace (Fin n)) :
    ((univ.filter fun y => trace T y = trace T x).card:ℝ) * 2^(T.queried x).card = 2^n := by
  classical
  let J := T.queried x
  let box i : Finset Bool := if i ∈ J then {x i} else univ
  have eq : univ.filter (fun y => trace T y = trace T x) = Fintype.piFinset box := by
    ext y; simp only [mem_filter,mem_univ,true_and,cylinder,Fintype.mem_piFinset]; constructor
    · intro h i; by_cases hi : i ∈ J
      · simpa [box,hi] using h i hi
      · simp [box,hi]
    · intro h i hi; change i ∈ J at hi; simpa [box,hi] using h i
  have sz (i) : (box i).card = if i ∈ J then 1 else 2 := by by_cases h : i ∈ J <;> simp [box,h]
  rw [eq,Fintype.card_piFinset]; simp_rw [sz]
  have pr : (∏ i, if i ∈ J then 1 else 2) = 2^Jᶜ.card := by
    calc _ = ∏ i : Fin n, if i ∈ Jᶜ then 2 else 1 := by
           apply prod_congr rfl; intro i _; by_cases e : i ∈ J <;> simp [e]
         _ = _ := by
           rw [← prod_filter,show (univ.filter fun i => i ∈ Jᶜ) = Jᶜ by ext; simp]; simp
  rw [pr,Nat.cast_pow,Nat.cast_ofNat, ← pow_add]; congr 1; simp [J]

/-- **Uniform query cost from the number of decision-tree leaves.** At a binary tree's
internal nodes read individual bits of a uniform $n$-bit input. Count a coordinate once
per run even if it is visited several times. If the tree has $s$ leaves, counted as
positions rather than by their Boolean output labels, the expected number of distinct
coordinates visited is at most $\log_2 s$. No balance or read-once assumption is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 8.62, p. 230, specifies average query cost, and Exercise 8.43, p.
243, asks for the logarithmic size bound. The base-two bound on the expected number of
distinct queries with repeated tests allowed is proved here. -/
theorem mean_distinct_queries_le_log_leaves {n : ℕ} (T : DecisionTree (Fin n)) :
    (𝔼 x : ConfigSpace (Fin n), ((T.queried x).card:ℝ)) * Real.log 2 ≤
      Real.log T.queryLeafCount := by
  classical
  have num (U : DecisionTree (Fin n)) : (paths U).card ≤ U.queryLeafCount := by
    induction U with
    | leaf => simp [paths,queryLeafCount]
    | node i l r hl hr =>
      exact (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans hl) (card_image_le.trans hr))
  have total : (∑ x : ConfigSpace (Fin n), (2:ℝ)^(T.queried x).card) ≤
      ∑ _z ∈ paths T, (2:ℝ)^n := by
    conv_lhs =>
      rw [← sum_fiberwise_of_maps_to (t := paths T) (g := trace T) (fun x _ => trace_mem T x)]
    apply sum_le_sum; intro z _; by_cases h : ∃ x, trace T x = z
    · obtain ⟨x,rfl⟩ := h; let D := (T.queried x).card
      have cp (y) (hy : trace T y = trace T x) : (T.queried y).card = D := by
        have setEq {U : DecisionTree (Fin n)} (u v) (eq : trace U v = trace U u) :
            U.queried v = U.queried u := by
          induction U with
          | leaf => rfl
          | node i l r hl hr => cases a : u i <;> cases b : v i <;> simp_all [queried,trace]
        rw [setEq x y hy]
      calc _ = ∑ _y ∈ univ.filter (fun y => trace T y = trace T x), (2:ℝ)^D :=
               sum_congr rfl (fun y hy => by rw [cp y (mem_filter.mp hy).2])
           _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; exact (count_fiber T x).le
    · have empty : univ.filter (fun y => trace T y = z) = ∅ :=
        filter_false_of_mem fun y _ => not_exists.mp h y
      simp [empty]
  have pos : 0 < T.queryLeafCount := lt_of_lt_of_le
    (card_pos.mpr ⟨trace T (fun _ => false),trace_mem T _⟩) (num T)
  let L : ℝ := T.queryLeafCount
  have lp : 0 < L := by dsimp [L]; exact_mod_cast pos
  have point (x : ConfigSpace (Fin n)) : ((T.queried x).card:ℝ)*Real.log 2 - Real.log L ≤
      (2:ℝ)^(T.queried x).card/L - 1 := by
    simpa only [Real.log_div (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)) lp.ne',Real.log_pow] using
      Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^(T.queried x).card/L by positivity)
  have av := expect_le_expect (s := univ) fun x _ => point x
  simp only [expect_sub_distrib, ← expect_mul,Fintype.expect_const,div_eq_mul_inv] at av
  have ub : (𝔼 x : ConfigSpace (Fin n), (2:ℝ)^(T.queried x).card) ≤ L := by
    rw [Fintype.expect_eq_sum_div_card]; apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    simp only [sum_const,nsmul_eq_mul] at total
    have card : Fintype.card (ConfigSpace (Fin n)) = 2^n := by simp [ConfigSpace]
    rw [card,Nat.cast_pow,Nat.cast_ofNat]
    exact total.trans (mul_le_mul_of_nonneg_right
      (by dsimp [L]; exact_mod_cast num T) (by positivity))
  have z := mul_le_mul_of_nonneg_right ub (inv_nonneg.mpr lp.le)
  rw [mul_inv_cancel₀ lp.ne'] at z; linarith

end StatMech.OSSS.DecisionTree
