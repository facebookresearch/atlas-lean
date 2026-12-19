/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.GameTheory.MixedPayoffComputations

/-!
# Unilateral mixing against pure opponents

When every player other than `i` plays a point mass, a mixed profile `w` draws the profile
`Function.update s i b` with probability `w i b`, where `s` collects the point masses. Any
expectation under the product law therefore reduces to an average over player `i`'s own
actions. As a consequence a pure Nash equilibrium of a `StrategicGame`, played as point masses,
is a mixed Nash equilibrium of its finite payoff table.

## Main results

* `sum_prod_weights_eq_sum_update`: the product-law expectation reduces to player `i`'s own
  mixed action when the others play point masses.
* `isMixedNash_single_of_isNash`: a pure Nash equilibrium is a mixed Nash equilibrium.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, pp. 32–33,
  Definition 32.3 (mixed strategy Nash equilibrium) and the remark after it: a Nash equilibrium,
  played as degenerate mixed strategies, is a mixed strategy Nash equilibrium
  (`isMixedNash_single_of_isNash`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- **Unilateral mixing.** If every player `j ≠ i` plays the point mass at `s j`, the product
law of the mixed profile `w` gives the profile `Function.update s i b` the probability `w i b`,
so the expectation of any `f` is player `i`'s average of `f ∘ Function.update s i`. -/
theorem sum_prod_weights_eq_sum_update (w : ∀ j, StdSimplex ℝ (A j)) (s : ∀ j, A j) (i : ι)
    (hw : ∀ j, j ≠ i → w j = StdSimplex.single (s j)) (f : (∀ j, A j) → ℝ) :
    ∑ a, (∏ j, (w j).weights (a j)) * f a = ∑ b, (w i).weights b * f (Function.update s i b) := by
  classical
  have hprod : ∀ a : ∀ j, A j, ∏ j, (w j).weights (a j) =
      if a = Function.update s i (a i) then (w i).weights (a i) else 0 := by
    intro a
    split_ifs with ha
    · rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ j ∈ univ.erase i, (w j).weights (a j) = 1 := by
        refine prod_eq_one fun j hj => ?_
        have hji : j ≠ i := ne_of_mem_erase hj
        have haj : a j = s j := by
          have := congrFun ha j
          rwa [Function.update_of_ne hji] at this
        rw [hw j hji, StdSimplex.weights_single, haj, Finsupp.single_eq_same]
      rw [hrest, mul_one]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
      have hji : j ≠ i := by
        rintro rfl
        exact hj (Function.update_self j (a j) s).symm
      rw [Function.update_of_ne hji] at hj
      refine prod_eq_zero (mem_univ j) ?_
      rw [hw j hji, StdSimplex.weights_single, Finsupp.single_eq_of_ne hj]
  simp only [hprod, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => a i) (fun b => Function.update s i b) (fun _ _ => mem_univ _)
    (fun b _ => ?_) (fun a ha => ?_) (fun b _ => Function.update_self i b s) (fun a ha => ?_)
  · simp
  · exact ((mem_filter.mp ha).2).symm
  · rw [← (mem_filter.mp ha).2]

/-- **Pure equilibria are mixed equilibria.** A pure Nash equilibrium of a strategic game with
finitely many players and finite action sets, played as point masses, is a mixed Nash
equilibrium of its payoff table. -/
theorem isMixedNash_single_of_isNash (G : StrategicGame ι A) (σ : ∀ j, A j)
    (hσ : G.IsNash σ) : IsMixedNash G.payoff (fun j => StdSimplex.single (σ j)) := by
  intro i τ
  rw [expectedPayoff_single]
  unfold expectedPayoff
  rw [sum_prod_weights_eq_sum_update _ σ i (fun j hj => by rw [Function.update_of_ne hj])]
  rw [Function.update_self]
  calc ∑ b, τ.weights b * G.payoff i (Function.update σ i b)
      ≤ ∑ b, τ.weights b * G.payoff i σ :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          ((G.isNash_iff_update_le σ).mp hσ i b) (τ.weights_nonneg b)
    _ = G.payoff i σ := by rw [← sum_mul, τ.total_of_fintype, one_mul]

end MathlibExt.GameTheory.MixedNashExistence
