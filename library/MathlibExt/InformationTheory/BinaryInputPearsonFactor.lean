/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set

/-- **The Pearson contraction of a binary-input channel is a skew Le Cam divergence.**
Let a binary-input channel have finite output alphabet and nonnegative probability rows
$P,Q$. Fix a reference input with probability $0<b<1$ on the second symbol. For every other
bias $a\in[0,1]$, the output Pearson divergence from the reference output is the input
Pearson divergence times $c=b(1-b)\sum_y (P_y-Q_y)^2/((1-b)P_y+bQ_y)$. Common zero output
cells contribute zero. Thus $c$ is the smallest admissible contraction factor, independent of
$a$, and lies between zero and one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.2, Theorem 33.6(c)–(d), pp. 631–632, for the binary Pearson factor
whose optimization over reference laws gives the skew Le Cam characterization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_input_pearson_factor {Y : Type*} [Fintype Y] (P Q : Y → ℝ)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) (pn : ∑ y, P y = 1) (qn : ∑ y, Q y = 1)
    {b : ℝ} (hb : b ∈ Set.Ioo 0 1) :
    let mix := fun (a : ℝ) y => (1-a)*P y+a*Q y
    let input := fun a : ℝ => (a-b)^2/b+((1-a)-(1-b))^2/(1-b)
    let out := fun a : ℝ => ∑ y, (mix a y-mix b y)^2/mix b y
    let c := b*(1-b)*∑ y, (P y-Q y)^2/mix b y
    c ∈ Set.Icc 0 1 ∧ (∀ a, out a = c*input a) ∧
      ∀ k : ℝ, (∀ a ∈ Set.Icc 0 1, out a ≤ k*input a) ↔ c ≤ k := by
  intro mix input out c
  have b0 := hb.1; have bc := sub_pos.mpr hb.2
  have m0 y : 0 ≤ mix b y := add_nonneg (mul_nonneg bc.le (hp _)) (mul_nonneg b0.le (hq _))
  have non : 0 ≤ c := mul_nonneg (mul_pos b0 bc).le
    (sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (m0 _))
  have row y : b*(1-b)*((P y-Q y)^2/mix b y) ≤ b*P y+(1-b)*Q y := by
    rcases (m0 y).eq_or_lt with h|h
    · rw [← h,div_zero,mul_zero]
      exact add_nonneg (mul_nonneg b0.le (hp _)) (mul_nonneg bc.le (hq _))
    · rw [mul_div_assoc',div_le_iff₀ h]; dsimp only [mix]; nlinarith [mul_nonneg (hp y) (hq y)]
  have le := sum_le_sum (s := univ) fun y _ => row y
  simp only [← mul_sum,sum_add_distrib,pn,qn,mul_one] at le
  have inp a : input a = (a-b)^2/(b*(1-b)) := by dsimp [input]; field_simp [b0.ne',bc.ne']; ring
  have eq a : out a = c*input a := by
    have diff y : mix a y-mix b y=(a-b)*(Q y-P y) := by dsimp [mix]; ring
    dsimp only [out,c]; rw [inp]
    have flip y : (Q y-P y)^2=(P y-Q y)^2 := by ring
    simp_rw [diff,mul_pow,flip,mul_div_assoc,← mul_sum]; field_simp [b0.ne',bc.ne']
  refine ⟨⟨non,by dsimp only [c]; linarith⟩,eq,?_⟩; intro k
  constructor
  · intro H; have H0 := H 0 (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    rw [eq] at H0; apply le_of_mul_le_mul_right H0; rw [inp]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr b0.ne)) (mul_pos b0 bc)
  · intro h a _; rw [eq,inp]
    exact mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) (mul_pos b0 bc).le)

end InformationTheory
