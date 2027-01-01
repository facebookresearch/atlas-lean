/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **At the first reachable posterior reversal, an exact price separates sampling from stopping.**
Two hypotheses give a positive response with probabilities $0<p<q<1$. Conditional on
the hypothesis, inspections are independent Bernoulli draws with the same $p$ or $q$
at every step. With nonnegative prior masses $x,y$, score a correct decision by one
and charge $c\ge0$ per inspection.
Let $V_k$ be optimal excess score above always choosing the first hypothesis, without
normalizing the masses: at zero steps take the better terminal decision; at each further
step one may stop or buy a response and continue on its two posterior mass pairs.
If $yq^n\le xp^n$, $V_{n+1}$ is $\max(0,G)$, where $G$ is $yq^{n+1}-xp^{n+1}$ less the price
times $\sum_{j=0}^n(xp^j+yq^j)$.
Thus even when no policy of depth $n$ can profit, depth $n+1$ can pay for sampling.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.7(b), p. 330, poses prior-weighted binary testing.
Proved here: the sharp finite-horizon value in the first reachable reversal regime.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem last_path_sequential_frontier (p q c : ℝ) (pp : 0 < p) (pq : p < q) (qu : q < 1)
    (cn : 0 ≤ c) (V : ℕ → ℝ → ℝ → ℝ) (terminal : ∀ x y, V 0 x y = max 0 (y - x))
    (step : ∀ n x y, V (n + 1) x y = max (max 0 (y - x))
      (V n (x * p) (y * q) + V n (x * (1 - p)) (y * (1 - q)) - c * (x + y)))
    (n : ℕ) (x y : ℝ) (xn : 0 ≤ x) (yn : 0 ≤ y) (limit : y * q ^ n ≤ x * p ^ n) :
    V (n+1) x y=max 0 (y*q^(n+1)-x*p^(n+1)-c*(∑ j∈range (n+1), (x*p^j+y*q^j))) := by
  have qp := pp.trans pq
  have prior k (a b : ℝ) (bn : 0≤b) (h : b*q^k≤a*p^k) : b≤a := by
    apply le_of_mul_le_mul_right _ (pow_pos pp k)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le pq.le k) bn).trans h
  have dead k (a b : ℝ) (an : 0≤a) (bn : 0≤b) (h : b*q^k≤a*p^k) : V k a b=0 := by
    induction k generalizing a b with
    | zero => rw [terminal,max_eq_left]; simpa using sub_nonpos.mpr (prior 0 a b bn h)
    | succ k ih =>
      have yes : (b*q)*q^k≤(a*p)*p^k := by simpa only [pow_succ',mul_assoc] using h
      have prev : b*q^k≤a*p^k := by
        apply le_of_mul_le_mul_right _ pp
        exact (mul_le_mul_of_nonneg_left pq.le (mul_nonneg bn (pow_nonneg qp.le k))).trans
          (by simpa only [pow_succ,mul_assoc] using h)
      have no : (b*(1-q))*q^k≤(a*(1-p))*p^k := by
        calc _ = b*q^k*(1-q) := by ring
             _ ≤ a*p^k*(1-p) := by gcongr
             _ = _ := by ring
      rw [step,max_eq_left (sub_nonpos.mpr (prior _ a b bn h)),ih _ _ (by positivity)
        (by positivity) yes,ih _ _ (mul_nonneg an (by linarith)) (mul_nonneg bn (by linarith)) no]
      simp [mul_nonneg cn (add_nonneg an bn)]
  induction n generalizing x y with
  | zero =>
    have le := prior 0 x y yn limit
    have t : y*(1-q)≤x*(1-p) := by gcongr
    rw [step,terminal,terminal,max_eq_left (sub_nonpos.mpr le),max_eq_left (sub_nonpos.mpr t)]
    simp only [Nat.zero_add,pow_one,sum_range_one,pow_zero,mul_one,add_zero]
    rcases le_total (y*q-x*p) 0 with h|h
    · rw [max_eq_left h,max_eq_left (by linarith only [mul_nonneg cn (add_nonneg xn yn)]),
        max_eq_left (by linarith only [h,mul_nonneg cn (add_nonneg xn yn)])]
    · rw [max_eq_right h]
  | succ n ih =>
    have yes : (y*q)*q^n≤(x*p)*p^n := by simpa only [pow_succ',mul_assoc] using limit
    have no : (y*(1-q))*q^(n+1)≤(x*(1-p))*p^(n+1) := by
      calc _ = y*q^(n+1)*(1-q) := by ring
           _ ≤ x*p^(n+1)*(1-p) := by gcongr
           _ = _ := by ring
    rw [step,max_eq_left (sub_nonpos.mpr (prior _ x y yn limit)),ih _ _ (by positivity)
      (by positivity) yes,dead _ _ _ (mul_nonneg xn (by linarith)) (mul_nonneg yn (by linarith)) no]
    rw [sum_range_succ' (fun j => x*p^j+y*q^j)]; simp only [pow_zero,mul_one,add_zero]
    have part : (∑ j∈range (n+1), (x*p^(j+1)+y*q^(j+1)))=
        ∑ j∈range (n+1), (x*p*p^j+y*q*q^j) := by
      apply sum_congr rfl; intro j _; rw [pow_succ',pow_succ']; ring
    rw [part,pow_succ' q (n+1),pow_succ' p (n+1)]
    generalize (∑ j∈range (n+1), (x*p*p^j+y*q*q^j))=z
    have h := mul_nonneg cn (add_nonneg xn yn)
    rcases le_total (y*q*q^(n+1)-x*p*p^(n+1)-c*z) 0 with t|t
    · rw [max_eq_left t,max_eq_left (by linarith only [h]),max_eq_left (by linarith only [t,h])]
    · rw [max_eq_right t]; congr 1; ring

end InformationTheory
