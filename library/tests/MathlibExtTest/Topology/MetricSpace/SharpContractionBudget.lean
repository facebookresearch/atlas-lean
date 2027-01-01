/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.SharpContractionBudget
import Mathlib.Tactic.NormNum

/-! # Finite-horizon guarantees, individual constraints, and borderline parameters -/

open Function Set ContractingWith
open scoped NNReal

namespace SharpContractionBudgetTest

-- Lebl I v6.3, §7.6, Ex. 7.6.8(a), p. 300: specialize the existing a priori estimate.
example {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X] {k : ℝ≥0} {f : X → X}
    (hf : ContractingWith k f) (u : ℕ → X) (hu : ∀ n, u (n + 1) = f (u n)) (p : X)
    (hp : IsFixedPt f p) (n : ℕ) : dist p (u n) ≤ (k : ℝ) ^ n * dist (u 1) (u 0) / (1 - k) := by
  have hu' (j : ℕ) : u j = f^[j] (u 0) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hu, ih, iterate_succ_apply']
  have h := hf.apriori_dist_iterate_fixedPoint_le (u 0) n
  rw [← hf.fixedPoint_unique hp, ← hu', dist_comm (u n) p, ← hu 0, dist_comm (u 0) (u 1)] at h
  simpa [mul_comm] using h

-- With D=16, s=1, and k=1/2, the first-step information cuts the initial worst error to 2.
example {X : Type*} [MetricSpace X] {f : X → X} (hf : ContractingWith (1 / 2) f)
    (hD : ∀ a b : X, dist a b ≤ 16) {x p : X} (hp : IsFixedPt f p) (hs : dist x (f x) ≤ 1) :
    dist (f^[4] x) p ≤ 1 / 8 := by
  have H := hf.dist_iterate_le_joint_bound hp hD hs 4
  norm_num at H
  exact H

-- The threshold is uniform over all starting points, even if only the diameter is known.
example {X : Type} [MetricSpace X] {f : X → X} (hf : ContractingWith (1 / 2) f)
    (hD : ∀ a b : X, dist a b ≤ 16) (x p : X) (hp : IsFixedPt f p) {n : ℕ} (hn : 20 ≤ n) :
    dist (f^[n] x) p ≤ (1 / 2 : ℝ) ^ 16 :=
  isLeast_uniform_half_contraction_steps.1 X f hf hD x p hp n hn

-- Applying the witness at the book's constants shows that the 19th iterate can still fail.
example : let I := Icc (0 : ℝ) (min 16 (8 / (1 - ((1 / 2 : ℝ≥0) : ℝ))))
          ∃ (f : I → I) (x p : I), ContractingWith (1 / 2) f ∧ IsFixedPt f p ∧
            (∀ a b : I, dist a b ≤ 16) ∧ (1 / 2 : ℝ) ^ 16 < dist (f^[19] x) p := by
  obtain ⟨f, x, p, hf, hp, hd, _, h⟩ := exists_interval_attaining_joint_bound
    (1 / 2) (by norm_num) (D := 16) (s := 8) (by norm_num) (by norm_num)
  refine ⟨f, x, p, hf, hp, hd, ?_⟩
  rw [h]; norm_num

-- Zero Lipschitz bound: n=0 can have a positive error, but the first iterate is fixed.
example {X : Type*} [MetricSpace X] {f : X → X} (hf : ContractingWith 0 f)
    (hD : ∀ a b : X, dist a b ≤ 3) {x p : X} (hp : IsFixedPt f p) : f x = p := by
  have H := hf.dist_iterate_le_joint_bound hp hD (hD x (f x)) 1
  simpa using H

-- Initial stationarity makes the error zero already at step zero, independent of diameter.
example {X : Type*} [MetricSpace X] {k : ℝ≥0} {f : X → X} (hf : ContractingWith k f)
    {D : ℝ} (hD : ∀ a b : X, dist a b ≤ D) {x p : X} (hp : IsFixedPt f p)
    (hx : dist x (f x) ≤ 0) : x = p := by
  have H := hf.dist_iterate_le_joint_bound hp hD hx 0
  have hD' := dist_nonneg.trans (hD x p)
  simpa [min_eq_right hD'] using H

end SharpContractionBudgetTest
