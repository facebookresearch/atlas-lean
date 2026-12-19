/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.QueryMeasures
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

@[expose] public section

namespace StatMech.OSSS

open Finset
open scoped BigOperators

open Convexity DecisionTree

/-- **Influence requires inspection.** Run an exact randomized decision tree for $f$, a finitely
supported mixture of deterministic trees each computing $f$, under independent Bernoulli inputs
with parameter $p$ on a finite coordinate set. For each coordinate, the probability of a pivotal
input is bounded by the probability that the algorithm reads the coordinate. In particular the
sign-valued $p$-biased influence, equal to $4p(1-p)$ times that pivotal probability, satisfies
the same upper bound. Repeated inspections count only once in the probability of reading.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 8.45(a), p. 243, asks for an influence upper bound by the
probability of querying a coordinate. Proposition 8.45, p. 223, identifies biased sign
influence with normalized pivotal probability. The unscaled pivotal bound and the scaled
inequality for a finite mixture of exact trees admitting repeated inspections are proved here. -/
theorem pivotality_le_query_probability {E : Type*} [Fintype E] [DecidableEq E]
    (p : Set.Icc (0 : ℝ) 1) (f : ConfigSpace E → Bool) (D : StdSimplex ℝ (DecisionTree E))
    (ok : ∀ T ∈ D.weights.support, T.Computes f) (i : E) :
    let ν := bernoulliWeight (E := E) p.val
    let pivot := infl ν (fun x => if f x then (1 : ℝ) else 0) i
    let query := D.weights.sum fun T w => w * reveal ν T i
    pivot ≤ query ∧ 4 * p.val * (1 - p.val) * pivot ≤ query := by
  classical
  intro ν pivot query
  have prob : IsProbWeight ν := bernoulliWeight_isProbWeight p.property.1 p.property.2
  have lower T (ht : T ∈ D.weights.support) : pivot ≤ reveal ν T i := by
    apply expect_mono prob; intro ω
    change |(if f (setOpen i ω) then (1 : ℝ) else 0) - (if f (setClosed i ω) then 1 else 0)| ≤ _
    by_cases h : i ∈ T.queried ω
    · simpa [← ok T ht (setOpen i ω), ← ok T ht (setClosed i ω),h,evalR] using
        T.abs_evalR_diff_le_one i ω
    · have force (b : Bool) : f (Function.update ω i b) = f ω := by
        rw [← ok T ht _, ← ok T ht ω]; apply T.eval_eq_of_agree_on_queried
        intro j hj
        have ne : j ≠ i := fun e => h (e ▸ hj)
        exact Function.update_of_ne ne ..
      simp [setOpen,setClosed,force,h]
  have bound : pivot ≤ query := by
    have sum := sum_le_sum (s := D.weights.support) fun T ht =>
      mul_le_mul_of_nonneg_left (lower T ht) (D.weights_nonneg T)
    rw [← sum_mul,show (∑ T ∈ D.weights.support, D.weights T) = 1 from D.total,one_mul] at sum
    exact sum
  have nn : 0 ≤ pivot := infl_nonneg prob _ _
  exact ⟨bound,(mul_le_of_le_one_left nn (by nlinarith [sq_nonneg (2*p.val-1)])).trans bound⟩

end StatMech.OSSS
