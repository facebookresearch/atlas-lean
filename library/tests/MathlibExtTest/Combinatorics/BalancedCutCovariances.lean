/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedCutCovariances
import Mathlib.Tactic

/-! # Edge correlations in balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan samples vertex sides independently and computes an expected unweighted cut. Here the sides have fixed equal sizes and the second-order calculation is local. -/

open MathlibExt.Combinatorics.BalancedCutCovariances Finset
namespace BalancedCutCovariancesTest
-- On four vertices the three bisections up to complement have crossing vectors on the
-- edges 01,02,23. The first and last are identical; the middle one is negatively correlated.
private def side (s i : Fin 4) : Bool := decide (i=0 ∨ i=s)
private def e (s i j : Fin 4) : ℚ := if side s i = side s j then 0 else 1
example : (∑ s : Fin 3, e s.succ 0 1 * e s.succ 2 3)/3 - (2/3 : ℚ)^2 = 2/9 ∧
    (∑ s : Fin 3, e s.succ 0 1 * e s.succ 0 2)/3 - (2/3 : ℚ)^2 = -1/9 := by
  decide +kernel
example {R : Type*} [Fintype R] (p : R → ℝ) (v : R → Fin 4 → ℝ) (m : ℕ → ℝ)
    (h : Balanced p v m) (hp : ∑ r, p r = 1) : m 2 = -1/3 ∧ m 4 = 1 := by
  have H := moments p v m h hp (by simp); norm_num at H ⊢; exact H

-- The concrete uniform bisection of six vertices, through the public API: the same edge
-- (given reversed), adjacent edges and disjoint edges.
example : MathlibExt.Probability.FiniteProbability.covariance uniformBisection
    (fun S : Bisection (Fin 6) ↦ crosses S 0 1) (fun S ↦ crosses S 1 0) = 6/25 := by
  have H := (bisection_covariance (V := Fin 6) (by decide) 0 1 1 0 (by decide) (by decide)).1
    (by decide)
  rw [H]; norm_num
example : MathlibExt.Probability.FiniteProbability.covariance uniformBisection
    (fun S : Bisection (Fin 6) ↦ crosses S 0 1) (fun S ↦ crosses S 2 1) = -3/50 := by
  have H := (bisection_covariance (V := Fin 6) (by decide) 0 1 2 1 (by decide) (by decide)).2.1
    (by decide)
  rw [H]; norm_num
example : MathlibExt.Probability.FiniteProbability.covariance uniformBisection
    (fun S : Bisection (Fin 6) ↦ crosses S 0 1) (fun S ↦ crosses S 2 3) = 1/25 := by
  have H := (bisection_covariance (V := Fin 6) (by decide) 0 1 2 3 (by decide) (by decide)).2.2
    (by decide)
  rw [H]; norm_num

-- A weighted cut with a reversed parallel edge and a negative weight: the edges 01 and 10
-- with weights 1 and -2 give the variance of one crossing indicator, 6/25.
example : MathlibExt.Probability.FiniteProbability.variance uniformBisection
    (fun S : Bisection (Fin 6) ↦ 1 * crosses S 0 1 + (-2) * crosses S 1 0) = 6/25 := by
  have H := (bisection_covariance (V := Fin 6) (by decide) 0 1 1 0 (by decide) (by decide)).1
    (by decide)
  have Hs := (bisection_covariance (V := Fin 6) (by decide) 0 1 0 1 (by decide) (by decide)).1
    rfl
  have Hr := (bisection_covariance (V := Fin 6) (by decide) 1 0 1 0 (by decide) (by decide)).1
    rfl
  have Ht := (bisection_covariance (V := Fin 6) (by decide) 1 0 0 1 (by decide) (by decide)).1
    (by decide)
  have hsum := MathlibExt.Probability.FiniteProbability.covariance_sum_mul_sum
    (uniformBisection (V := Fin 6)) univ univ ![1, -2] ![1, -2]
    ![fun S ↦ crosses S 0 1, fun S ↦ crosses S 1 0] ![fun S ↦ crosses S 0 1, fun S ↦ crosses S 1 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  rw [← MathlibExt.Probability.FiniteProbability.covariance_self, hsum, H, Hs, Hr, Ht]
  norm_num

-- The weighted identity `weighted` on the same law, at the same reversed parallel pair.
example :
    let v := (bisectionSign : Bisection (Fin 6) → Fin 6 → ℝ)
    let w : Fin 2 → ℝ := ![1, -2]
    let e := fun r (i : Fin 2) ↦ (1 - v r (![0, 1] i) * v r (![1, 0] i))/2
    (∑ r, uniformBisection r * (∑ i, w i * e r i)^2) -
      ((∑ i, w i) * ((1 - bisectionMoment (Fin 6) 2)/2))^2 = 6/25 := by
  intro v w e
  have h := bisection_balanced (V := Fin 6) (by decide)
  have hp := uniformBisection_sum (V := Fin 6)
  have m2 := (moments _ _ _ h hp (by simp)).1
  have H := weighted _ _ _ h hp (![0, 1] : Fin 2 → Fin 6) ![1, 0] (by decide) w
  simp only at H
  rw [H]
  have k1 (x y : Fin 6) : ∑ r, uniformBisection r * (bisectionSign r x * bisectionSign r y *
      (bisectionSign r x * bisectionSign r y)) = 1 := by
    rw [← hp]; refine sum_congr rfl fun r _ ↦ ?_
    linear_combination uniformBisection r *
      ((bisectionSign r y * bisectionSign r y) * h.1 r x + h.1 r y)
  have k2 (x y : Fin 6) : ∑ r, uniformBisection r * (bisectionSign r x * bisectionSign r y *
      (bisectionSign r y * bisectionSign r x)) = 1 := by
    rw [← hp]; refine sum_congr rfl fun r _ ↦ ?_
    linear_combination uniformBisection r *
      ((bisectionSign r y * bisectionSign r y) * h.1 r x + h.1 r y)
  simp [w, Fin.sum_univ_two, k1, k2, m2]
  norm_num
end BalancedCutCovariancesTest
