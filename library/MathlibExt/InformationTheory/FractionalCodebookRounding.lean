/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Finset Real
open scoped NNReal

private lemma rounded_peak {X : Type*} [Fintype X] (p r : X → ℝ) (g : X → ℝ≥0)
    (M : ℝ) (hM : 1 ≤ M) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ M * p x) (hr1 : ∑ x, r x ≤ 1) (k : ℕ) :
    (1-exp (-(k:ℝ)/M))*(∑ x, r x * g x) ≤
      ∑ c : Fin k → X, (∏ i, p (c i)) * (↑(univ.sup fun i => g (c i)) : ℝ) := by
  classical
  let T := ∑ x, r x*(g x:ℝ)
  let a := 1-1/M
  have pos : 0 < M := by linarith
  have a0 : 0 ≤ a := sub_nonneg.mpr ((div_le_one pos).mpr hM)
  have T0 : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (hr x).1 (g x).coe_nonneg
  let peak := fun (n : ℕ) (c : Fin n → X) => (↑(univ.sup fun j => g (c j)) : ℝ)
  let w := fun (n : ℕ) (c : Fin n → X) => ∏ i, p (c i)
  let E := fun n => ∑ c, w n c*peak n c
  have step (b : ℝ) (hb : 0 ≤ b) : a*b + T/M ≤ ∑ x, p x * max b (g x : ℝ) := by
    have point (x) : r x*(g x:ℝ) ≤ r x*b + M*p x*(max b (g x:ℝ)-b) := by
      have h := mul_le_mul_of_nonneg_left (le_max_right b (g x:ℝ)) (hr x).1
      have hh := mul_le_mul_of_nonneg_right (hr x).2 (sub_nonneg.mpr (le_max_left b (g x:ℝ)))
      linarith
    have h := sum_le_sum (s := univ) fun x _ => point x
    simp only [mul_assoc,mul_sub,sum_add_distrib,← mul_sum,sum_sub_distrib,
      ← sum_mul,hp1,one_mul] at h
    change (1-1/M)*b + (∑ x,r x*(g x:ℝ))/M ≤ _
    field_simp; nlinarith [mul_le_mul_of_nonneg_right hr1 hb]
  have next_mean (n) : a*E n + T/M ≤ E (n+1) := by
    have norm : ∑ c, w n c = 1 := by dsimp [w]; rw [← Fintype.sum_pow,hp1,one_pow]
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have next (x c) : peak (n+1) (e (x,c)) = max (peak n c) (g x) := by
      simp [peak,e,Fin.univ_succ,Finset.sup_map,Function.comp_def,max_comm]
    change _ ≤ ∑ c, w (n+1) c * peak (n+1) c
    rw [← e.sum_comp, Fintype.sum_prod_type]; simp_rw [next]
    have prod (x c) : w (n+1) (e (x,c)) = p x*w n c := by simp [e,w,Fin.prod_univ_succ]
    simp_rw [prod]; rw [sum_comm]
    calc _ = ∑ c, w n c*(a*peak n c + T/M) := by
           simp only [E,mul_add,sum_add_distrib,← sum_mul,← mul_sum,← mul_left_comm a, norm,one_mul]
         _ ≤ ∑ c, w n c*∑ x, p x * max (peak n c) (g x : ℝ) := by
           apply sum_le_sum; intro c _; apply mul_le_mul_of_nonneg_left
           · exact step _ (NNReal.coe_nonneg _)
           · exact prod_nonneg fun i _ => hp _
         _ = _ := by
           apply sum_congr rfl; intro c _; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  have hk (n) : (1-a^n)*T ≤ E n := by
    induction n with
    | zero => simp [E,w,peak]
    | succ n ih =>
      have e : (1-a^(n+1))*T = a*((1-a^n)*T) + T/M := by rw [pow_succ]; dsimp [a]; field_simp; ring
      exact e ▸ (add_le_add (mul_le_mul_of_nonneg_left ih a0) le_rfl).trans (next_mean n)
  have ha : a^k ≤ exp (-(k:ℝ)/M) := by
    rw [show -(k:ℝ)/M = (k:ℝ)*(-(1/M)) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ a0 (one_sub_le_exp_neg _) _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) T0).trans (hk k)

/-- **Random rounding of a fractional channel codebook.** Let $W(x,y)$ be the probability of
output $y$ on input $x$ for a channel with finite input and output alphabets. Assign each
input a weight $0\le\pi_x\le1$ with $M=\sum_x\pi_x\ge1$. Draw $k\ge0$ codewords independently,
using probabilities $\pi_x/M$. For the resulting codebook $C$, its total decoding success
$S(C)$ sums the largest sampled likelihood $W(x,y)$ at each output $y$, with maximum zero
for an empty codebook. For any assignment $0\le r_{x,y}\le\pi_x$ satisfying
$\sum_x r_{x,y}\le1$ at each output, its fractional success is
$L(r)=\sum_y\sum_x r_{x,y}W(x,y)$. Then $\mathbb E[S(C)]\ge(1-e^{-k/M})L(r)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §18.7, (18.21) and Theorem 18.15, pp. 368–369.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fractional_codebook_rounding {X Y : Type*} [Fintype X] [Fintype Y] (W : X → PMF Y)
    (π : X → ℝ) (hπ : ∀ x, π x ∈ Set.Icc 0 1) (M : ℝ) (hM : 1 ≤ M) (hsize : ∑ x, π x = M)
    (k : ℕ) (r : X → Y → ℝ) (hr : ∀ x y, r x y ∈ Set.Icc 0 (π x)) (hr1 : ∀ y, ∑ x, r x y ≤ 1) :
    (1-exp (-(k:ℝ)/M))*(∑ y, ∑ x, r x y*(W x y).toReal) ≤
      ∑ c : Fin k → X, (∏ i, π (c i)/M) * ∑ y, (↑(univ.sup fun i => (W (c i) y).toNNReal) : ℝ) := by
  classical
  have pos : 0 < M := by linarith
  simp only [mul_sum]; rw [sum_comm (f := fun (c : Fin k → X) y =>
    (∏ i, π (c i)/M) * (↑(univ.sup fun i => (W (c i) y).toNNReal) : ℝ))]
  apply sum_le_sum; intro y _; rw [← mul_sum]
  exact rounded_peak (fun x => π x/M) (fun x => r x y) (fun x => (W x y).toNNReal) M hM
    (fun x => div_nonneg (hπ x).1 pos.le) (by rw [← sum_div,hsize,div_self pos.ne'])
    (fun x => ⟨(hr x y).1, by simpa [mul_comm M,div_mul_cancel₀ _ pos.ne'] using (hr x y).2⟩)
    (hr1 y) k

end InformationTheory
