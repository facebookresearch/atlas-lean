/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Calibrating the exponential variational bound for relative entropy.**
On a finite alphabet let $P$ be a law and $Q$ a strictly positive law. Fix a real score $g$
and set $Z=\sum_x Q_x e^{g_x}$. Among shifts $g+a$, the exponential score
$E_P(g+a)-E_Q e^{g+a}+1$ has unique maximizer $a=-\log Z$, with value $E_P g-\log Z$.
Its shortfall from $D(P\Vert Q)$ is exactly $D(P\Vert R)$ for $R_x=Q_xe^{g_x}/Z$. Thus
calibration makes the score tight precisely when the tilted law $R$ equals $P$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.13, Example 7.6 and Theorem 7.27, (7.92)–(7.95), pp. 150–151, gives the
variational scores and the optimization over shifts. The proof of Theorem 4.6, p. 72, gives the
gap as KL to the tilted law. This formalization computes the unique optimal shift for a fixed
finite score and characterizes when its calibrated value equals KL.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_score_calibration {X : Type*} [Fintype X] [Nonempty X]
    (P Q g : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (pn : ∑ x, P x = 1)
    (qn : ∑ x, Q x = 1) :
    let Z := ∑ x, Q x*exp (g x)
    let R := fun x => Q x*exp (g x)/Z
    let D := fun (q : X → ℝ) => ∑ x, P x*log (P x/q x)
    let value := (∑ x, P x*g x)-log Z
    let F := fun a => (∑ x, P x*(g x+a))-∑ x, Q x*(exp (g x+a)-1)
    F (-log Z) = value ∧ (∀ a, F a ≤ value ∧ (F a = value ↔ a = -log Z)) ∧
      D Q - value = D R ∧ (value = D Q ↔ R = P) := by
  classical
  intro Z R D value F
  have z : 0 < Z := sum_pos (fun x _ => mul_pos (hq x) (exp_pos _)) univ_nonempty
  have r0 x : 0<R x := div_pos (mul_pos (hq _) (exp_pos _)) z
  have rn : ∑ x, R x=1 := by dsimp only [R]; rw [← sum_div,div_self z.ne']
  have gap a : value-F a = exp (a+log Z)-(a+log Z)-1 := by
    dsimp only [F,value]
    simp_rw [mul_add,exp_add,mul_sub,← mul_assoc,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,pn,qn,mul_one,one_mul,exp_log z]; dsimp only [Z]; ring
  have eq : D Q-value = D R := by
    have row x : P x*log (P x/Q x)-(P x*g x-P x*log Z) = P x*log (P x/R x) := by
      by_cases h : P x=0
      · simp [h]
      · rw [log_div h (hq _).ne',log_div h (r0 _).ne']; dsimp only [R]
        rw [log_div (mul_pos (hq _) (exp_pos _)).ne' z.ne',
          log_mul (hq _).ne' (exp_pos _).ne',log_exp]; ring
    dsimp only [D,value]; rw [← one_mul (log Z),← pn, sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => row x
  have divergence : D R = 0 ↔ P=R := by
    have e x : R x*klFun (P x/R x) = P x*log (P x/R x)-P x+R x := by
      dsimp [klFun]; field_simp [(r0 x).ne']; ring
    have id : (∑ x, R x*klFun (P x/R x)) = D R := by
      simp_rw [e,sum_add_distrib,sum_sub_distrib,pn,rn]; dsimp [D]; ring
    rw [← id,sum_eq_zero_iff_of_nonneg (fun x _ =>
      mul_nonneg (r0 x).le (klFun_nonneg (div_nonneg (hp _) (r0 _).le)))]; constructor
    · intro h; funext x; have k := (mul_eq_zero.mp (h x (mem_univ _))).resolve_left (r0 x).ne'
      exact (div_eq_one_iff_eq (r0 x).ne').mp
        ((klFun_eq_zero_iff (div_nonneg (hp _) (r0 _).le)).mp k)
    · intro e x _; rw [congrFun e x,div_self (r0 x).ne',klFun_one,mul_zero]
  refine ⟨by have := gap (-log Z); simp at this; linarith,?_,eq,?_⟩
  · intro a; have cmp := add_one_le_exp (a+log Z); have e := gap a
    refine ⟨by linarith,?_⟩; constructor
    · intro h; by_contra ne
      have := add_one_lt_exp (by intro h'; apply ne; linarith : a+log Z ≠ 0); linarith
    · rintro rfl; simp at e; linarith
  · rw [eq_comm (a := R) (b := P),← divergence,← eq,sub_eq_zero]; exact eq_comm

end InformationTheory
