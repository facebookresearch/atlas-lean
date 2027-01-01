/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A product-of-gains criterion for signal survival under noisy recursive majority.**
Three independent signs with common mean $x$ are combined by majority, then independently
flipped with mean multiplier $r_j$ at layer $j$. Let $A_n$ be the product of the linear
gains $3r_j/2$ up to depth $n$. From any positive initial mean, the output means stay
uniformly positive exactly when $x_0^{-2}+\sum_{j<n}A_j^2$ is bounded by a constant
times $A_n^2$ at every depth. The stated bounds apply to arbitrary varying layer noise
with $0<r_j\le1$ at every layer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.6, p. 44, defines recursive majority functions. The
variable-noise balanced-tree criterion is proved here. -/
theorem variable_majority_signal (u : ℝ) (hu : u ∈ Set.Ioc 0 1) (r : ℕ → ℝ)
    (hr : ∀ j, r j ∈ Set.Ioc 0 1) :
    let prob := fun x : ℝ => (1+x)/2
    let maj := fun p : ℝ => p^3+3*p^2*(1-p)
    let x : ℕ → ℝ := Nat.rec u (fun j v => r j*(2*maj (prob v)-1))
    let A := fun n => ∏ j ∈ range n, (3*r j/2)
    let B := fun n => ∑ j ∈ range n, A j^2
    (∀ n, x n ∈ Set.Ioc 0 1 ∧ 1/u^2+B n/2 ≤ A n^2/x n^2 ∧
      A n^2/x n^2 ≤ 1/u^2+2*B n) ∧
      ((∃ e>0, ∀ n, e ≤ x n) ↔ ∃ C : ℝ, ∀ n, 1/u^2+B n ≤ C*A n^2) := by
  intro prob maj x A B
  have step n : x (n+1)=(3*r n/2)*x n*(1-x n^2/3) := by
    change r n*(2*maj (prob (x n))-1)=_; dsimp only [maj,prob]; ring
  have clamp n : x n∈Set.Ioc (0:ℝ) 1 := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      have sq := pow_le_one₀ ih.1.le ih.2 (n := 2)
      rw [step]; constructor
      · exact mul_pos (mul_pos (by have := (hr n).1; positivity) ih.1) (by linarith only [sq])
      · have z := mul_nonneg (sq_nonneg (1-x n)) (show 0≤2+x n by linarith only [ih.1])
        have le : x n*(3-x n^2)/2≤1 := by nlinarith only [z]
        nlinarith only [mul_le_mul_of_nonneg_left le (hr n).1.le,(hr n).2]
  have inc n : A (n+1)=A n*(3*r n/2) := prod_range_succ ..
  have ap n : 0<A n := prod_pos fun j _ => by have := (hr j).1; positivity
  have ib n : B (n+1)=B n+A n^2 := sum_range_succ ..
  let ratio := fun n => A n^2/x n^2
  have bd n : A n^2/2≤ratio (n+1)-ratio n ∧ ratio (n+1)-ratio n≤2*A n^2 := by
    have px := (clamp n).1; have sq := pow_le_one₀ px.le (clamp n).2 (n := 2)
    have pd : 0<3-x n^2 := by linarith only [sq]
    have id : ratio (n+1)-ratio n=A n^2*((6-x n^2)/(3-x n^2)^2) := by
      dsimp only [ratio]; rw [inc,step]; field_simp [px.ne',(hr n).1.ne',pd.ne']; ring
    rw [id]; have pos := sq_pos_of_pos pd
    have l : 1/2≤(6-x n^2)/(3-x n^2)^2 := by
      apply (le_div_iff₀ pos).mpr
      nlinarith only [sq,sq_nonneg (x n),mul_nonneg (sq_nonneg (x n)) (sub_nonneg.mpr sq)]
    have h : (6-x n^2)/(3-x n^2)^2≤2 := by
      apply (div_le_iff₀ pos).mpr; nlinarith only [sq,sq_nonneg (x n^2-1)]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (A n)),
      mul_le_mul_of_nonneg_left h (sq_nonneg (A n))]
  have est n : 1/u^2+B n/2≤ratio n ∧ ratio n≤1/u^2+2*B n := by
    induction n with
    | zero => simp [ratio,A,B,x]
    | succ n ih => rw [ib]; constructor <;> linarith only [ih.1,ih.2,(bd n).1,(bd n).2]
  refine ⟨fun n => ⟨clamp n,est n⟩,?_⟩; constructor
  · rintro ⟨e,pe,h⟩; refine ⟨2/e^2,?_⟩; intro n
    have low := (est n).1; have cmp := pow_le_pow_left₀ pe.le (h n) 2
    have le : ratio n≤A n^2/e^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos pe) cmp
    have intermediate : 1/u^2+B n ≤ 2*(A n^2/e^2) := by
      linarith only [low,le,one_div_pos.mpr (sq_pos_of_pos hu.1)]
    exact intermediate.trans_eq (by ring)
  · rintro ⟨C,h⟩; have pos : 0<C := by
      have z : 1/u^2≤C := by simpa [A,B] using h 0
      exact (one_div_pos.mpr (sq_pos_of_pos hu.1)).trans_le z
    refine ⟨1/(1+2*C),one_div_pos.mpr (by linarith),?_⟩; intro n
    have e : ratio n≤(2*C)*A n^2 := by
      linarith only [(est n).2,h n,one_div_pos.mpr (sq_pos_of_pos hu.1)]
    have v := (div_le_iff₀ (sq_pos_of_pos (clamp n).1)).mp e
    have big : 1≤2*C*x n^2 := by
      apply le_of_mul_le_mul_left (a := A n^2) _ (sq_pos_of_pos (ap n)); linarith only [v]
    apply (div_le_iff₀ (by linarith only [pos] : 0<1+2*C)).mpr
    nlinarith only [big,(clamp n).1,
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le pos.le) (clamp n).1.le) (sub_nonneg.mpr (clamp
      n).2)]

end MathlibExt.Probability
