/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The probabilistic upper bound on the domination number

Every finite graph on `n` vertices with minimum degree `δ` has a dominating set of size at most
`n * (1 + log (1 + δ)) / (1 + δ)`.

The proof is the first-moment argument of Alon and Spencer (*The Probabilistic Method*, §1.2): pick
each vertex independently with probability `p`, and add every vertex whose closed neighbourhood
missed the random set. The expected size is `n * p + ∑ v, (1 - p) ^ (deg v + 1)`; the expectation is
written here as an explicit weighted sum over all subsets, and some subset does at least as well as
the average. Taking `p = log (1 + δ) / (1 + δ)` and `1 - p ≤ exp (-p)` gives the bound.

## Main results

* `SimpleGraph.exists_dominating_card_le`: the domination bound.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V]

private lemma sum_weight_mul_card_add_card_undominated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) :
    let U : Finset V := Finset.univ
    let C : V → Finset V := fun v => insert v (G.neighborFinset v)
    let W : Finset V → ℝ := fun X => (∏ _i ∈ X, p) * ∏ _i ∈ (U \ X), (1 - p)
    (∑ X ∈ U.powerset, W X) = 1 ∧
      ∑ X ∈ U.powerset, W X * ((X.card : ℝ) + ((U.filter fun v => Disjoint X (C v)).card : ℝ)) =
        (Fintype.card V : ℝ) * p + ∑ v ∈ U, (1 - p) ^ (C v).card := by
  intro U C W
  have hdis (D : Finset V) :
      ∑ X ∈ U.powerset, (if Disjoint X D then W X else 0) = (1-p)^D.card := by
    calc
      _ = ∏ i ∈ U, ((if i ∉ D then p else 0) + (1 - p)) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun X _ => ?_
        simp only [W, Finset.prod_ite_zero, ite_mul, zero_mul, Finset.disjoint_left]
      _ = ∏ i ∈ U, (if i ∈ D then 1 - p else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ D <;> simp [hi]
      _ = _ := by simp [U]
  have hmass : ∑ X ∈ U.powerset, W X = 1 := by simpa using hdis ∅
  refine ⟨hmass, ?_⟩
  have hmem (a : V) : ∑ X ∈ U.powerset, (if a ∈ X then W X else 0) = p := by
    have h := hdis {a}
    simp only [Finset.disjoint_singleton_right, Finset.card_singleton, pow_one,
      ← Finset.sum_filter] at h ⊢
    linarith [hmass, Finset.sum_filter_add_sum_filter_not U.powerset (a ∈ ·) W]
  have hcount (r : Finset V → V → Prop) [∀ X, DecidablePred (r X)] :
      ∑ X ∈ U.powerset, W X * ((U.filter (r X)).card : ℝ) =
        ∑ v ∈ U, ∑ X ∈ U.powerset, (if r X v then W X else 0) := by
    simp_rw [Finset.natCast_card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_comm
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simpa [W, U] using
      (hcount fun X v => v ∈ X).trans (Finset.sum_congr rfl fun v _ => hmem v)
  · exact (hcount fun X v => Disjoint X (C v)).trans (Finset.sum_congr rfl fun v _ => hdis (C v))

private lemma exists_dominating_card_le_expectation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D : Finset V,
      (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) * p +
        ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) := by
  let U : Finset V := Finset.univ
  let C : V → Finset V := fun v => insert v (G.neighborFinset v)
  let W : Finset V → ℝ := fun X => (∏ _i ∈ X, p) * ∏ _i ∈ (U \ X), (1-p)
  let Y : Finset V → Finset V := fun X => U.filter fun v => Disjoint X (C v)
  let F : Finset V → ℝ := fun X => (X.card : ℝ) + ((Y X).card : ℝ)
  obtain ⟨hmass, hmean⟩ := sum_weight_mul_card_add_card_undominated G p
  have hW (X : Finset V) : 0 ≤ W X :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => hp0)
      (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr hp1)
  obtain ⟨X, _, hmin⟩ := Finset.exists_min_image U.powerset F (Finset.powerset_nonempty U)
  let D := X ∪ Y X
  refine ⟨D, ?_, ?_⟩
  · intro v
    by_cases hd : Disjoint X (C v)
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩))
    obtain ⟨w, hwX, hwC⟩ := Finset.not_disjoint_iff.mp hd
    rcases Finset.mem_insert.mp hwC with rfl | hwN
    · exact Or.inl (Finset.mem_union_left _ hwX)
    · exact Or.inr ⟨w, Finset.mem_union_left _ hwX, (G.mem_neighborFinset v w).mp hwN⟩
  · calc
      (D.card : ℝ) ≤ F X := by
        dsimp [D, F]
        exact_mod_cast Finset.card_union_le X (Y X)
      _ = ∑ Z ∈ U.powerset, W Z * F X := by rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ ∑ Z ∈ U.powerset, W Z * F Z :=
        Finset.sum_le_sum fun Z hZ => mul_le_mul_of_nonneg_left (hmin Z hZ) (hW Z)
      _ = _ := hmean

/-- **Domination bound.** Every finite graph with minimum degree `δ` has a dominating set `D` (every
vertex lies in `D` or is adjacent to a vertex of `D`) with
`#D ≤ n * (1 + log (1 + δ)) / (1 + δ)`, where `n` is the number of vertices. -/
theorem exists_dominating_card_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V,
      (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) ∧
      (#D : ℝ) ≤
        (Fintype.card V : ℝ) *
          (1 + Real.log (1 + (G.minDegree : ℝ))) / (1 + (G.minDegree : ℝ)) := by
  classical
  let n : ℝ := Fintype.card V
  let d : ℝ := G.minDegree
  let p : ℝ := Real.log (1 + d) / (1 + d)
  have hd0 : 0 ≤ d := by positivity
  have hden : 0 < 1 + d := by positivity
  have hp0 : 0 ≤ p := by
    dsimp [p]
    exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hden)
  have hlog : Real.log (1 + d) ≤ d := by
    have := Real.log_le_sub_one_of_pos hden
    linarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_one hden).mpr
    linarith
  obtain ⟨D, hdom, hcard⟩ := exists_dominating_card_le_expectation G p hp0 hp1
  refine ⟨D, hdom, hcard.trans ?_⟩
  have hclosed (v : V) : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem]
    · rw [G.card_neighborFinset_eq_degree]
    · simp [G.mem_neighborFinset]
  have hddeg (v : V) : G.minDegree + 1 ≤ G.degree v + 1 := by
    exact Nat.add_le_add_right (G.minDegree_le_degree v) 1
  have hbase0 : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hbase1 : 1-p ≤ 1 := by linarith
  calc
    n * p + ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) ≤
        n * p + ∑ _v ∈ (Finset.univ : Finset V), (1-p)^(G.minDegree+1) := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro v hv
          rw [hclosed v]
          exact pow_le_pow_of_le_one hbase0 hbase1 (hddeg v)
    _ = n * p + n * (1-p)^(G.minDegree+1) := by
          simp [n]
    _ ≤ n * p + n / (1+d) := by
          apply add_le_add_right
          have hpow : (1-p)^(G.minDegree+1) ≤ Real.exp (-(p * (G.minDegree+1))) := by
            calc
              (1-p)^(G.minDegree+1) ≤ (Real.exp (-p))^(G.minDegree+1) := by
                exact pow_le_pow_left₀ hbase0 (Real.one_sub_le_exp_neg p) _
              _ = Real.exp (-(p * (G.minDegree+1))) := by
                rw [← Real.exp_nat_mul]
                congr 1
                norm_num [Nat.cast_add, Nat.cast_one]
                ring
          have hpd : p * (G.minDegree+1 : ℝ) = Real.log (1+d) := by
            dsimp [p, d]
            field_simp
            ring
          rw [hpd] at hpow
          rw [Real.exp_neg, Real.exp_log hden] at hpow
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = n * (1 + Real.log (1+d)) / (1+d) := by
          dsimp [p]
          field_simp
          ring
    _ = (Fintype.card V : ℝ) *
          (1 + Real.log (1 + (G.minDegree : ℝ))) / (1 + (G.minDegree : ℝ)) := by rfl

end SimpleGraph
