/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace InformationTheory
open Finset

/-- **The exact variance penalty for a nonoptimal importance proposal.**
Let $p$ and $f$ be real vectors on a finite set with $Z=\sum_i|p_i f_i|>0$, and put
$\mu=\sum_i p_i f_i$. For every probability vector $q$ that is positive wherever $p_i f_i\ne0$,
the draw $p_i f_i/q_i$ under $q$ has mean $\mu$. Among these $q$, the variance of the draw is
least exactly at the proposal proportional to $|p_i f_i|$, with minimum $Z^2-\mu^2$, and the
excess is $Z^2$ times the Pearson divergence from that proposal to $q$. Cells outside both
supports contribute zero. The target-law reading is the special case $p\ge0$, $\sum_i p_i=1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.28, p. 337, studies a likelihood-weighted estimator
under proposal sampling. The optimizing proposal, uniqueness, and exact variance penalty for
signed finite integrands are derived here, not the exercise's sample-size thresholds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem importance_proposal_variance_gap {X : Type*} [Fintype X]
    (p f : X → ℝ) (hZ : 0 < ∑ i, |p i * f i|) :
    let g := fun i => p i * f i
    let μ := ∑ i, g i
    let Z := ∑ i, |g i|
    let opt := fun i => |g i| / Z
    let admissible := fun q : X → ℝ => (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ i, q i = 0 → g i = 0
    let V := fun q : X → ℝ => ∑ i, q i * (g i / q i - μ)^2
    admissible opt ∧ IsLeast {v | ∃ q, admissible q ∧ V q = v} (Z^2 - μ^2) ∧
      ∀ q, admissible q → (∑ i, q i * (g i / q i)) = μ ∧
        V q = Z^2 - μ^2 + Z^2 * ∑ i, (opt i-q i)^2 / q i ∧
        (V q = Z^2 - μ^2 ↔ q = opt) := by
  classical
  intro g μ Z opt admissible V
  have zp : Z ≠ 0 := hZ.ne'
  have oz i : 0 ≤ opt i := div_nonneg (abs_nonneg _) hZ.le
  have on : ∑ i, opt i = 1 := by dsimp only [opt]; rw [←sum_div]; exact div_self hZ.ne'
  have ok : admissible opt := ⟨oz,on,fun i h => by
    have e := (div_eq_zero_iff.mp h).resolve_right hZ.ne'; exact abs_eq_zero.mp e⟩
  have calcV (q : X → ℝ) (hq : admissible q) :
      (∑ i, q i * (g i/q i)) = μ ∧
      V q = Z^2 - μ^2 + Z^2 * ∑ i, (opt i-q i)^2 / q i := by
    have lin i : q i * (g i / q i) = g i := by
      by_cases h : q i=0
      · simp [h,hq.2.2 i h]
      · field_simp
    have atom i : q i*(g i/q i-μ)^2 = Z^2*((opt i-q i)^2/q i) +
        (2*Z)*|g i| - (2*μ)*g i + q i*(μ^2-Z^2) := by
      by_cases h : q i = 0
      · simp [h,hq.2.2 i h]
      · dsimp only [opt]; field_simp [h,zp]; nlinarith only [sq_abs (g i)]
    refine ⟨by simp only [lin];rfl,?_⟩
    dsimp only [V]; simp_rw [atom]; simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,
      hq.2.1,one_mul]; change Z^2 * _ + 2*Z*Z - 2*μ*μ + (μ^2-Z^2) = _; ring
  have unique (q : X → ℝ) (h : admissible q) : V q = Z^2-μ^2 ↔ q = opt := by
    rw [(calcV q h).2]; constructor
    · intro hEq
      have zero : Z^2 * (∑ i, (opt i-q i)^2/q i) = 0 := by linarith only [hEq]
      have tot := (mul_eq_zero.mp zero).resolve_left (pow_ne_zero 2 hZ.ne')
      funext i
      by_cases hi : q i = 0
      · simp [opt,h.2.2 i hi,hi]
      · have cell := (sum_eq_zero_iff_of_nonneg
          (fun i _ => div_nonneg (sq_nonneg _) (h.1 i))).mp tot i (mem_univ _)
        have sq := (div_eq_zero_iff.mp cell).resolve_right hi
        nlinarith only [sq, sq_nonneg (opt i-q i)]
    · rintro rfl; simp
  refine ⟨ok,⟨⟨opt,ok,(unique opt ok).2 rfl⟩,?_⟩,fun q h =>
    ⟨(calcV q h).1,(calcV q h).2,unique q h⟩⟩
  rintro _ ⟨q,h,rfl⟩; rw [(calcV q h).2]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (h.1 i))))

end InformationTheory
