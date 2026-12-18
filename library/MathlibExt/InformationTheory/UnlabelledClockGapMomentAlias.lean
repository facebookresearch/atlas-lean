/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Two gap moments can leave two different total scales for a race of exponential clocks.**
Use the unlabelled gap law for independent exponential clocks of positive scales $u,v$:
its remaining waiting time is exponential of scale $u$ or $v$, with probabilities
$u/(u+v)$ and $v/(u+v)$. Let $m$ be its mean and $d$ half its second raw moment. A total
scale $s$ can give these moments exactly when $m<s\le2m$ and $s(3m-s)=2d$. For every such
$s$ the unordered scales are the two roots with sum $s$ and product $s(s-m)/2$.
In particular $m^2\le d\le 9m^2/8$. Equality at the upper end forces total scale $3m/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential laws with different rates).
Proved here: gap-moment feasibility, the inverse quadratic and its sharp upper boundary.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unlabelled_clock_gap_moment_alias :
    let G := fun (j : ℕ) (u v : ℝ) =>
      (u*(∫ x : ℝ in Ioi 0,exp (-x)*(u*x)^j)+v*(∫ x : ℝ in Ioi 0,exp (-x)*(v*x)^j))/(u+v)
    ∀ m d s : ℝ,0<m →
      ((∃ u v : ℝ,0<u ∧ 0<v ∧ u+v=s ∧ G 1 u v=m ∧ G 2 u v=2*d) ↔
        m<s ∧ s≤2*m ∧ s*(3*m-s)=2*d) ∧
      (∀ u v : ℝ,0<u → 0<v → u+v=s → G 1 u v=m → u*v=s*(s-m)/2) ∧
      (m<s → s≤2*m → s*(3*m-s)=2*d →
        m^2≤d ∧ d≤9*m^2/8 ∧ (d=9*m^2/8 ↔ s=3*m/2)) := by
  intro G
  have moment (j : ℕ) (u : ℝ) : (∫ x : ℝ in Ioi 0,exp (-x)*(u*x)^j)=u^j*j.factorial := by
    have h := Real.Gamma_eq_integral (show 0<(j:ℝ)+1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h
    have e : (∫ x : ℝ in Ioi 0,exp (-x)*x^j)=(j.factorial:ℝ) := by simpa using h.symm
    simp_rw [mul_pow,show ∀ x : ℝ,exp (-x)*(u^j*x^j)=u^j*(exp (-x)*x^j) by intro; ring]
    rw [integral_const_mul,e]
  have first u v : G 1 u v=(u^2+v^2)/(u+v) := by dsimp only [G]; rw [moment,moment]; norm_num; ring
  have second u v : G 2 u v=2*(u^3+v^3)/(u+v) := by
    dsimp only [G]; rw [moment,moment]; norm_num; ring
  intro m d s mp
  have prod u v (up : 0<u) (vp : 0<v) (sum : u+v=s) (one : G 1 u v=m) : u*v=s*(s-m)/2 := by
    rw [first,div_eq_iff (add_pos up vp).ne'] at one; rw [←sum]; nlinarith only [one]
  refine ⟨⟨?_,?_⟩,prod,?_⟩
  · rintro ⟨u,v,up,vp,sum,h,k⟩; have z := prod u v up vp sum h
    rw [first,div_eq_iff (add_pos up vp).ne'] at h
    rw [second,div_eq_iff (add_pos up vp).ne'] at k; subst s
    refine ⟨?_,?_,?_⟩
    · exact (lt_of_mul_lt_mul_right (show m*(u+v)<(u+v)*(u+v) by
        nlinarith only [h,mul_pos up vp]) (add_nonneg up.le vp.le))
    · exact (le_of_mul_le_mul_right (show (u+v)*(u+v)≤2*m*(u+v) by
        nlinarith only [h,sq_nonneg (u-v)]) (add_pos up vp))
    · apply (mul_right_cancel₀ (add_pos up vp).ne'); linear_combination 3*(u+v)*(-h)+k
  · rintro ⟨lt,le,eq⟩; have sp := mp.trans lt
    let z := sqrt (s*(2*m-s)); have sq : z^2=s*(2*m-s) := sq_sqrt (mul_nonneg sp.le (by linarith))
    have below : z<s := (sq_lt_sq₀ (sqrt_nonneg _) sp.le).mp (by
      nlinarith only [sq,mul_pos sp (sub_pos.mpr lt)])
    let u := (s+z)/2; let v := (s-z)/2
    have up : 0<u := by dsimp only [u]; linarith only [sp,sqrt_nonneg (s*(2*m-s))]
    have vp : 0<v := by dsimp only [v]; linarith only [below]
    have sum : u+v=s := by dsimp only [u,v]; ring
    refine ⟨u,v,up,vp,sum,?_,?_⟩
    · rw [first,div_eq_iff (add_pos up vp).ne',sum]; dsimp only [u,v]; nlinarith only [sq]
    · rw [second,div_eq_iff (add_pos up vp).ne',sum]; dsimp only [u,v]
      linear_combination (3*s/2)*sq+s*eq
  · intro lt le eq; have mid := sq_nonneg (s-3*m/2)
    have a := mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr le)
    refine ⟨by nlinarith only [eq,a],by nlinarith only [mid,eq],⟨?_,?_⟩⟩
    · intro e; apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; nlinarith only [eq,e]
    · intro h; rw [h] at eq; nlinarith only [eq]

end InformationTheory
