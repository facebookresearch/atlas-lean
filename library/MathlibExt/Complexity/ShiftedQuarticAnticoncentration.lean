/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset
open scoped BigOperators

/-- **Affine fourth-moment contraction prevents concentration around any center.**
Let a centered real input on a finite probability space have positive second moment $V$.
Suppose at multiplier $0\le r<1$ every affine test satisfies the $(2,4)$ norm comparison.
For $0<t<1$ and any real $c$, the probability of $|X-c|>t\sqrt V$ is at least
$[r^2((1-t^2)V+c^2)/(V+r^2c^2)]^2$. In particular it is at least $r^4(1-t^2)^2$;
no choice of center can lower the uniform guarantee.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.12(a–d), p. 272, which asks for the shifted anticoncentration
estimate and its center-sensitive refinement. The finite probability space version and treatment
of the zero multiplier are proved here. -/
theorem shifted_quartic_anticoncentration {A : Type*} [Fintype A] (w X : A → ℝ)
    (pw : ∀ x, 0 ≤ w x) (law : (∑ x, w x) = 1) (center : (∑ x, w x * X x) = 0)
    (V : ℝ) (var : (∑ x, w x * (X x) ^ 2) = V) (vpos : 0 < V) (r : Set.Ico (0 : ℝ) 1)
    (hc : ∀ a b : ℝ, (∑ x, w x*(a+r*b*X x)^4) ≤ (∑ x, w x*(a+b*X x)^2)^2)
    (t : Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    let P := ∑ x, if (t : ℝ)*sqrt V < |X x-c| then w x else 0
    let d := 1-(t:ℝ)^2
    (r:ℝ)^4*d^2 ≤ (r^2*(d*V+c^2)/(V+r^2*c^2))^2 ∧ (r^2*(d*V+c^2)/(V+r^2*c^2))^2 ≤ P := by
  classical
  intro P d; let a := (r:ℝ)^2; let K := V+a*c^2
  have ap : 0≤a := sq_nonneg _
  have kp : 0<K := add_pos_of_pos_of_nonneg vpos (mul_nonneg ap (sq_nonneg _))
  have ts : 0≤(t:ℝ)^2 := sq_nonneg _
  have dl : 0≤d := sub_nonneg.mpr (by
    nlinarith [mul_self_le_mul_self t.property.1.le t.property.2.le])
  have du : d≤1 := by dsimp only [d]; linarith
  have a1 : a≤1 := by dsimp only [a]; nlinarith [mul_self_le_mul_self r.property.1 r.property.2.le]
  have p0 : 0≤P := sum_nonneg fun x _ => by split_ifs <;> first | exact pw _ | rfl
  have weak : a*d≤a*(d*V+c^2)/K := by
    apply (le_div_iff₀ kp).mpr; dsimp only [K]
    have ad := mul_le_mul a1 du dl zero_le_one
    nlinarith only [mul_nonneg ap (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr ad))]
  constructor
  · change (r:ℝ)^4*d^2≤(a*(d*V+c^2)/K)^2
    rw [show (r:ℝ)^4*d^2=(a*d)^2 by dsimp [a]; ring]; gcongr
  rcases r.property.1.eq_or_lt with z|rp
  · simp [← z,p0]
  let Y x := (X x-c)^2; let hit x := (t:ℝ)*sqrt V < |X x-c|
  have moment (b : ℝ) : (∑ x,w x*(-c+b*X x)^2)=c^2+b^2*V := by
    simp_rw [show ∀ x,w x*(-c+b*X x)^2=w x*c^2-2*c*b*(w x*X x)+b^2*(w x*(X x)^2) by intro; ring,
      sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,center,var,law]; ring
  have m1 : (∑ x,w x*Y x)=V+c^2 := by simpa [Y,sub_eq_neg_add,add_comm] using moment 1
  have m2 : (∑ x,w x*(Y x)^2)≤(K/a)^2 := by
    have H := hc (-c) ((r:ℝ)⁻¹); rw [moment] at H; simp only [mul_inv_cancel₀ rp.ne',one_mul] at H
    convert H using 1
    · apply sum_congr rfl; intro x _; dsimp only [Y]; ring
    · dsimp only [K,a]; field_simp; ring
  let z x := if hit x then w x else 0
  have zs : (∑ x,z x)=P := rfl
  have zp x : 0≤z x := by dsimp only [z]; split_ifs <;> first | exact pw _ | rfl
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := z) (g := fun x => w x*(Y x)^2)
    (r := fun x => z x*Y x) (fun x _ => zp x) (fun x _ => mul_nonneg (pw _) (sq_nonneg _))
    (by intro x _; dsimp only [z]; split_ifs <;> nlinarith [mul_nonneg (pw x) (sq_nonneg (Y x))])
  have trunc x : w x*Y x ≤ z x*Y x+w x*((t:ℝ)^2*V) := by
    dsimp only [z]; split_ifs with h
    · linarith only [mul_nonneg (pw x) (mul_nonneg ts vpos.le)]
    · have le : |X x-c| ≤ (t:ℝ)*sqrt V := le_of_not_gt h
      have H := mul_self_le_mul_self (abs_nonneg _) le
      rw [← sq, sq_abs, ← sq,mul_pow,sq_sqrt vpos.le] at H
      simpa only [zero_mul,zero_add,Y] using mul_le_mul_of_nonneg_left H (pw x)
  have cut := sum_le_sum (s := univ) fun x _ => trunc x
  rw [m1,sum_add_distrib, ← sum_mul,law,one_mul] at cut
  have B : d*V+c^2≤∑ x,z x*Y x := by dsimp only [d]; linarith only [cut]
  have C := mul_self_le_mul_self (add_nonneg (mul_nonneg dl vpos.le) (sq_nonneg c)) B
  rw [zs] at cs; have T := cs.trans (mul_le_mul_of_nonneg_left m2 p0)
  change (a*(d*V+c^2)/K)^2≤P
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos kp),mul_pow]
  have az : 0<a := sq_pos_of_pos rp
  have H : (d*V+c^2)^2≤P*(K/a)^2 :=
    (by simpa only [sq] using C : (d*V+c^2)^2≤(∑ i,z i*Y i)^2) |>.trans T
  rw [div_pow,mul_div_assoc',le_div_iff₀ (sq_pos_of_pos az)] at H
  linarith only [H]

end MathlibExt.Complexity
