/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

/-- **Even-term comparison for two-point noise contraction.**
Take real moment exponents $1\le p\le q\le2$, with $q>1$. For each even index
$m=2k+2$, the generalized binomial coefficient at $q$, multiplied by
$(p/q)((p-1)/(q-1))^{k+1}$, is at most the coefficient at $p$. Here the coefficient
at $x$ is the product of $m$ descending factors starting at $x$, divided by $m!$;
after the first two factors, the remaining even number of signs cancel. This compares
the even terms in the expansion for an affine test of a fair bit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, displayed coefficient comparison in the proof of (10.4), p. 287, for
$1\le p<q\le2$; the equality case $p=q$ is proved here. -/
theorem even_two_point_coefficients (p q : ℝ) (hp : 1 ≤ p) (pq : p ≤ q) (hq : 1 < q)
    (upper : q ≤ 2) (k : ℕ) :
    let C := fun x : ℝ => x*(x-1)*(∏ j ∈ range (2*k), ((j:ℝ)+2-x)) / (2*k+2).factorial
    (p/q)*((p-1)/(q-1))^(k+1)*C q ≤ C p := by
  intro C; let r := (p-1)/(q-1)
  have qp := zero_lt_one.trans hq; have den := sub_pos.mpr hq
  have rn : 0≤r := div_nonneg (sub_nonneg.mpr hp) den.le
  have ro : r≤1 := (div_le_one den).mpr (by linarith)
  let P (x : ℝ) := ∏ j ∈ range (2*k), ((j:ℝ)+2-x)
  have non : 0 ≤ P q := prod_nonneg fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)]
  have le : P q ≤ P p := prod_le_prod₀ (fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)])
    (fun j _ => by linarith)
  have fact : (p/q)*r*(q*(q-1))=p*(p-1) := by dsimp only [r]; field_simp
  have scale : r^k*P q≤P p := (mul_le_of_le_one_left non (pow_le_one₀ rn ro)).trans le
  change (p/q)*r^(k+1)*(q*(q-1)*P q/(2*k+2).factorial)≤_
  dsimp only [C]; rw [pow_succ, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ = ((p/q)*r*(q*(q-1)))*(r^k*P q) := by ring
       _ = (p*(p-1))*(r^k*P q) := by rw [fact]
       _ ≤ p*(p-1)*P p :=
         mul_le_mul_of_nonneg_left scale (mul_nonneg (by linarith) (sub_nonneg.mpr hp))

end MathlibExt.Complexity
