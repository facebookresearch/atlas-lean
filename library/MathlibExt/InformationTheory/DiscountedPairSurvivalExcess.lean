/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Opposite recruitment tilts identify a hidden class share from excess joint survival.**
Compare the discounted joint survival of two exponential lifetimes under a shared rate
class and under independently assigned classes. In both models the lifetimes are independent
conditional on their assigned rates. The ordered rates $0<a<b$ may be unknown. In a
baseline population the slow-to-fast odds are $x^2$, with $x>0$. In two further populations
multiply and divide these odds by the same unknown $g^2>1$. Use one common nonnegative
discount $s$. Two models have the same three excess measurements exactly when their baseline
odds, recruitment factors and shape factors agree. The shape factor is twice the squared
rate difference divided by $(s+2a)(s+a+b)(s+2b)$. Individual rates need not be recovered.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential rates.
Proved here: calibration of opposite odds shifts from three excess-survival readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem discounted_pair_survival_excess (a b x g A B X G s : ℝ) (ap : 0 < a)
    (ab : a < b) (Ap : 0 < A) (AB : A < B) (xp : 0 < x) (Xp : 0 < X)
    (gp : 1 < g) (Gp : 1 < G) (sn : 0 ≤ s) :
    let p := fun u : ℝ => u^2/(1+u^2)
    let L := fun a b u : ℝ => p u/(s+2*a)+(1-p u)/(s+2*b)-
      ((p u)^2/(s+2*a)+2*p u*(1-p u)/(s+a+b)+(1-p u)^2/(s+2*b))
    let K := fun a b : ℝ => 2*(b-a)^2/((s+2*a)*(s+a+b)*(s+2*b))
    let F := fun a b x g : ℝ => (L a b x,L a b (x*g),L a b (x/g))
    F a b x g=F A B X G ↔ x=X ∧ g=G ∧ K a b=K A B := by
  intro p L K F
  let H := fun u : ℝ => u+1/u
  have hp u (up : 0<u) : 0<H u := add_pos up (one_div_pos.mpr up)
  have kg a b (ap : 0<a) (ab : a<b) : 0<K a b := by
    have bp := ap.trans ab; dsimp only [K]; positivity
  have form a b u (ap : 0<a) (ab : a<b) (up : 0<u) : L a b u=K a b/(H u)^2 := by
    have bp := ap.trans ab; have z := hp u up
    dsimp only [L,K,p,H]; field_simp; ring
  have g0 := zero_lt_one.trans gp; have G0 := zero_lt_one.trans Gp
  have calib u k (up : 0<u) (kp : 0<k) : H (u*k)/H u+H (u/k)/H u=k+1/k := by
    have t := hp u up; dsimp only [H] at t ⊢; field_simp; ring
  have ratios u v k j (up : 0<u) (vp : 0<v) (kp : 0<k) (jp : 0<j)
      (e : K a b/(H u)^2=K A B/(H v)^2)
      (f : K a b/(H k)^2=K A B/(H j)^2) : H k/H u=H j/H v := by
    have U := hp u up; have V := hp v vp; have N := hp k kp; have J := hp j jp
    have eq := (div_eq_div_iff (sq_pos_of_pos U).ne' (sq_pos_of_pos V).ne').mp e
    have ef := (div_eq_div_iff (sq_pos_of_pos N).ne' (sq_pos_of_pos J).ne').mp f
    apply (div_eq_div_iff U.ne' V.ne').mpr
    apply (sq_eq_sq₀ (mul_pos N V).le (mul_pos J U).le).mp
    apply mul_left_cancel₀ (kg _ _ ap ab).ne'; linear_combination (H k)^2*eq-(H u)^2*ef
  dsimp only [F]; simp only [Prod.mk.injEq]
  simp only [form _ _ _ ap ab xp,form _ _ _ ap ab (mul_pos xp g0),form _ _ _ ap ab (div_pos xp g0),
    form _ _ _ Ap AB Xp,form _ _ _ Ap AB (mul_pos Xp G0),form _ _ _ Ap AB (div_pos Xp G0)]
  constructor
  · rintro ⟨e,f,j⟩; have plus := ratios _ _ _ _ xp Xp (mul_pos xp g0) (mul_pos Xp G0) e f
    have minus := ratios _ _ _ _ xp Xp (div_pos xp g0) (div_pos Xp G0) e j
    have same : g+1/g=G+1/G := by rw [←calib _ _ xp g0,←calib _ _ Xp G0,plus,minus]
    have gg : g=G := by
      have nz : g*G-1≠0 :=
        ne_of_gt (by nlinarith only [gp,Gp,mul_pos (sub_pos.mpr gp) (sub_pos.mpr Gp)])
      apply sub_eq_zero.mp; apply (mul_right_cancel₀ nz); field_simp at same
      linear_combination same
    subst G
    have mulEq := (div_eq_div_iff (hp _ xp).ne' (hp _ Xp).ne').mp plus
    dsimp only [H] at mulEq; field_simp at mulEq
    have xx : x=X := by
      apply (sq_eq_sq₀ xp.le Xp.le).mp
      apply mul_right_cancel₀ (show g^2-1≠0 from ne_of_gt (by nlinarith only [gp,sq_nonneg (g-1)]))
      linear_combination mulEq
    subst X; exact ⟨rfl,rfl,(div_left_inj₀ (sq_pos_of_pos (hp _ xp)).ne').mp e⟩
  · rintro ⟨rfl,rfl,e⟩; rw [e]; simp

end InformationTheory
