/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A product of oracle estimates under a pooled variance budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates one bounded oracle average. The
multiple-factor variance game and its sampling prices are imposed here.
-/

@[expose] public section
namespace MathlibExt.Probability.ProductOracleLoadPriceSaddle
open Finset Real

/-- **Log relative second moment of a product estimate.**
Take independent factor estimates $X_i$ with nonzero means and relative variances
$\operatorname{Var}(X_i)/(\mathbb{E}X_i)^2=a_i/x_i$, where the loads $a_i$ are nonnegative
and each effort $x_i>0$ is real. Each factor contributes a multiplier $1+a_i/x_i$ to the
relative second moment of the product. Taking logarithms makes these contributions additive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers estimation of an oracle average. The
joint product objective here prices separate efforts before the individual variance loads are
known. -/
noncomputable def bill {I : Type*} [Fintype I] (a x : I → ℝ) := ∑ i,log (1+a i/x i)

private theorem tangent (u v : ℝ) (pu : 0 < u) (pv : 0 < v) : log u - log v ≤ (u - v) / v := by
  have h := log_le_sub_one_of_pos (div_pos pu pv); rw [log_div pu.ne' pv.ne'] at h
  calc _ ≤ u/v-1 := h
       _ = _ := by field_simp [pv.ne']

/-- **Prices determine both the minimax effort and the adversary's variance split.**
On a finite nonempty roster all unit prices are positive. An effort profile
is strictly positive with total cost $B>0$; the adversary chooses nonnegative
loads summing to $A>0$. Set $t=A/B$ and choose the common level $L$ making
$x_i=L/(1+tc_i)$ cost exactly $B$. The loads $a_i=tc_ix_i$ exhaust $A$.
Against those efforts no load profile costs more than the sum of the logs of
$1+tc_i$. Against those loads no other legal effort attains so small a bill.
Thus the common level equalizes load plus effort rather than effort alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies estimating a single bounded mean. The
saddle against an unknown allocation of relative variance belongs to this independent-product
model. -/
theorem saddle {I : Type*} [Fintype I] (o : I) (c : I → ℝ) (pc : ∀ i, 0 < c i)
    (A B : ℝ) (budget : 0 < A ∧ 0 < B) :
    let t := A/B; let L := B/(∑ i,c i/(1+t*c i)); let x := fun i ↦ L/(1+t*c i)
    let a := fun i ↦ t*c i*x i; let V := ∑ i,log (1+t*c i)
    (∀ i,0<x i ∧ 0<a i ∧ x i+a i=L) ∧ (∑ i,c i*x i)=B ∧ (∑ i,a i)=A ∧ bill a x=V ∧
      (∀ d : I → ℝ,(∀ i,0≤d i) → (∑ i,d i)=A → bill d x≤V) ∧
      ∀ z : I → ℝ,(∀ i,0<z i) → (∑ i,c i*z i)=B → (bill a z≤V ↔ z=x) := by
  classical
  intro t L x a V; have pt : 0<t := div_pos budget.1 budget.2
  have pd i : 0<1+t*c i := by have h := mul_pos pt (pc i); linarith only [h]
  have sumpos : 0<∑ i,c i/(1+t*c i) :=
    sum_pos' (fun i _ ↦ (div_pos (pc i) (pd i)).le) ⟨o,mem_univ _,div_pos (pc o) (pd o)⟩
  have pl : 0<L := div_pos budget.2 sumpos
  have px i : 0<x i := div_pos pl (pd i)
  have pa i : 0<a i := mul_pos (mul_pos pt (pc i)) (px i)
  have level i : x i+a i=L := by
    change x i+t*c i*x i=L
    linear_combination (div_mul_cancel₀ L (pd i).ne' : x i*(1+t*c i)=L)
  have cost : (∑ i,c i*x i)=B := by
    have eq i : c i*x i=L*(c i/(1+t*c i)) := by dsimp only [x]; ring
    simp only [eq,←mul_sum]; exact div_mul_cancel₀ _ sumpos.ne'
  have total : (∑ i,a i)=A := by
    simp only [a,mul_assoc,←mul_sum,cost]; exact div_mul_cancel₀ _ budget.2.ne'
  have ratio i : a i/x i=t*c i := mul_div_cancel_right₀ _ (px i).ne'
  have val : bill a x=V := by simp [bill,ratio,V]
  refine ⟨fun i ↦ ⟨px i,pa i,level i⟩,cost,total,val,?_,?_⟩
  · intro d hd sum; rw [←val]; apply sub_nonpos.mp; unfold bill; rw [←sum_sub_distrib]
    have bound i : log (1+d i/x i)-log (1+a i/x i)≤(d i-a i)/L := by
      have pdx : 0<1+d i/x i := by have z := div_nonneg (hd i) (px i).le; linarith
      apply (tangent _ _ pdx (by rw [ratio]; exact pd i)).trans_eq
      rw [←level i]; field_simp [(px i).ne',(add_pos (px i) (pa i)).ne']; ring
    exact (sum_le_sum (fun i _ ↦ bound i)).trans_eq (by
      rw [←sum_div,sum_sub_distrib,sum,total,sub_self,zero_div])
  · intro z pz eq; constructor
    · intro caps; by_contra ne; obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      let E := fun i ↦ t/L*(c i*x i-c i*z i)
      have e0 : (∑ i,E i)=0 := by simp [E,←mul_sum,sum_sub_distrib,cost,eq]
      have compare i : let R := (1+a i/x i)/(1+a i/z i); (1-R)-E i=
          a i*(z i-x i)^2/(x i*(z i+a i)*L) := by
        intro R; dsimp only [R,E]
        rw [show t/L*(c i*x i-c i*z i)=(t*c i)*(x i-z i)/L by ring,←ratio i,←level i]
        have cx := (pc i).ne'; have ex := (px i).ne'; have ez := (pz i).ne'
        field_simp [ex,ez,(add_pos (pz i) (pa i)).ne',(add_pos (px i) (pa i)).ne']; ring
      have pzx i : 0<1+a i/z i := by have h := div_pos (pa i) (pz i); linarith
      have denom i := mul_pos (mul_pos (px i) (add_pos (pz i) (pa i))) pl
      have lower i := tangent (1+a i/x i) (1+a i/z i) (by rw [ratio]; exact pd i) (pzx i)
      have localBound i : E i≤log (1+a i/z i)-log (1+a i/x i) := by
        have k := lower i; rw [sub_div,div_self (pzx i).ne'] at k
        have nn := div_nonneg (mul_nonneg (pa i).le (sq_nonneg (z i-x i))) (denom i).le
        have h := compare i; dsimp only at h; linarith only [k,nn,h]
      have strict : E j<log (1+a j/z j)-log (1+a j/x j) := by
        have k := lower j; rw [sub_div,div_self (pzx j).ne'] at k
        have nn := div_pos (mul_pos (pa j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))) (denom j)
        have h := compare j; dsimp only at h; linarith only [k,nn,h]
      have h := sum_lt_sum (fun i _ ↦ localBound i) ⟨j,mem_univ _,strict⟩
      rw [e0,sum_sub_distrib] at h
      change 0<bill a z-bill a x at h; linarith only [h,caps,val]
    · rintro rfl; exact val.le

end MathlibExt.Probability.ProductOracleLoadPriceSaddle
