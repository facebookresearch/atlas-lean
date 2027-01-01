/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Equal spending minimizes joint sensitivity–specificity uncertainty in a two-stratum audit.**
The screen-positive share $0<p<1$ is known. Let $u,v$ be the two within-stratum positive
proportions, both strictly interior. Use sample proportions from independent strata with iid
Bernoulli draws within each, under a fixed budget and positive, possibly unequal costs per
case. For the linearized sensitivity and specificity estimates,
the covariance determinant at spending fraction $t$ equals its balanced value divided by
$4t(1-t)$. Equal spending gives equal counts exactly when the costs per case agree.
For continuous spending fractions $0<t<1$, equal spending is uniquely optimal unless $u=v$.
On that exceptional line both marginal errors remain positive but their covariance matrix
has rank one for every interior allocation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662, asks about squared-loss estimation for Bernoulli
samples. Here the two conditional proportions describe strata of the screening audit.
Proved here: joint linearized audit risk, its singular case and the exact allocation penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_stratum_validation_determinant (p u v k l : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (kp : 0 < k) (lp : 0 < l) :
    let m := fun x y : ℝ => p*x+(1-p)*y
    let S := fun x y : ℝ => p*x/m x y; let T := fun x y : ℝ => (1-p)*(1-y)/(1-m x y)
    let A := deriv (fun x => S x v) u; let B := deriv (fun y => S u y) v
    let C := deriv (fun x => T x v) u; let D := deriv (fun y => T u y) v
    let X := fun t : ℝ => k*u*(1-u)/t; let Y := fun t : ℝ => l*v*(1-v)/(1-t)
    let vs := fun t => A^2*X t+B^2*Y t; let vt := fun t => C^2*X t+D^2*Y t
    let cov := fun t => A*C*X t+B*D*Y t; let K := fun t => vs t*vt t-(cov t)^2
    A*D-B*C=(p*(1-p))^2*(u-v)/((m u v)^2*(1-m u v)^2) ∧
      ∀ t∈Set.Ioo (0:ℝ) 1,0<vs t ∧ 0<vt t ∧
        K t-K (1/2)=K (1/2)*(2*t-1)^2/(4*t*(1-t)) ∧
        K (1/2)≤K t ∧ (K t=0 ↔ u=v) ∧ (K t=K (1/2) ↔ u=v ∨ t=1/2) := by
  intro m S T A B C D X Y vs vt cov K
  have pp := hp.1; have pc := sub_pos.mpr hp.2
  have mp : 0<m u v := add_pos (mul_pos pp hu.1) (mul_pos pc hv.1)
  have mc : 0<1-m u v := by
    dsimp only [m]; nlinarith only [mul_pos pp (sub_pos.mpr hu.2),mul_pos pc (sub_pos.mpr hv.2)]
  have dx : HasDerivAt (fun x => m x v) p u := by
    convert ((hasDerivAt_id u).const_mul p).add_const ((1-p)*v) using 1 <;> simp [m]
  have dy : HasDerivAt (fun y => m u y) (1-p) v := by
    convert (((hasDerivAt_id v).const_mul (1-p)).const_add (p*u)) using 1 <;> simp [m]
  have a : A=p*(1-p)*v/(m u v)^2 := by
    change deriv ((fun x : ℝ => p*id x)/(fun x => m x v)) u=_
    rw [(((hasDerivAt_id u).const_mul p).div dx mp.ne').deriv]
    simp
    dsimp only [m]
    ring
  have b : B= -(p*(1-p)*u)/(m u v)^2 := by
    change deriv ((fun _ : ℝ => p*u)/(fun y => m u y)) v=_
    rw [((hasDerivAt_const v (p*u)).div dy mp.ne').deriv]
    simp
    ring
  have c : C=p*(1-p)*(1-v)/(1-m u v)^2 := by
    change deriv ((fun _ : ℝ => (1-p)*(1-v))/(fun x => 1-m x v)) u=_
    rw [((hasDerivAt_const u ((1-p)*(1-v))).div (dx.const_sub 1) mc.ne').deriv]
    simp
    ring
  have d : D= -(p*(1-p)*(1-u))/(1-m u v)^2 := by
    change deriv ((fun y : ℝ => (1-p)*(1-id y))/(fun y => 1-m u y)) v=_
    rw [((((hasDerivAt_id v).const_sub 1).const_mul (1-p)).div (dy.const_sub 1) mc.ne').deriv]
    simp
    dsimp only [m]
    ring
  have det : A*D-B*C=(p*(1-p))^2*(u-v)/((m u v)^2*(1-m u v)^2) := by
    rw [a,b,c,d]; field_simp [mp.ne',mc.ne']; ring
  have dz : A*D-B*C=0 ↔ u=v := by rw [det]; simp [pp.ne',pc.ne',mp.ne',mc.ne',sub_eq_zero]
  have factor t : K t=(A*D-B*C)^2*X t*Y t := by dsimp only [K,vs,vt,cov]; ring
  have xn t (h : 0<t) : 0<X t := div_pos (mul_pos (mul_pos kp hu.1) (sub_pos.mpr hu.2)) h
  have yn t (h : t<1) : 0<Y t := div_pos (mul_pos (mul_pos lp hv.1) (sub_pos.mpr hv.2))
    (sub_pos.mpr h)
  have null t (xx : 0<X t) (yy : 0<Y t) : K t=0 ↔ u=v := by
    rw [factor]; simp only [mul_eq_zero,or_iff_left yy.ne',or_iff_left xx.ne',
      sq_eq_zero_iff,dz]
  have half := null (1/2) (xn _ (by norm_num)) (yn _ (by norm_num))
  refine ⟨det,?_⟩; intro t h
  have xx := xn t h.1; have yy := yn t h.2
  have ap : 0<A := a ▸ div_pos (mul_pos (mul_pos pp pc) hv.1) (sq_pos_of_pos mp)
  have cp : 0<C := c ▸ div_pos (mul_pos (mul_pos pp pc) (sub_pos.mpr hv.2)) (sq_pos_of_pos mc)
  have gap : K t-K (1/2)=K (1/2)*(2*t-1)^2/(4*t*(1-t)) := by
    rw [factor,factor]; dsimp only [X,Y]; field_simp [h.1.ne',(sub_pos.mpr h.2).ne']; ring
  have nn : 0≤K (1/2) := by
    rw [factor]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (xn _ (by norm_num)).le) (yn _ (by norm_num)).le
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos ap) xx) (mul_nonneg (sq_nonneg _) yy.le),
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos cp) xx) (mul_nonneg (sq_nonneg _) yy.le),
    gap,?_,?_,?_⟩
  · apply sub_nonneg.mp; rw [gap]
    exact div_nonneg (mul_nonneg nn (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) h.1.le) (sub_nonneg.mpr h.2.le))
  · exact null _ xx yy
  · rw [←sub_eq_zero,gap]
    have den : 4*t*(1-t)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) h.1.ne') (sub_pos.mpr h.2).ne'
    rw [div_eq_zero_iff,or_iff_left den,mul_eq_zero,half,sq_eq_zero_iff]
    apply or_congr Iff.rfl; constructor <;> intro z <;> linarith only [z]

end InformationTheory
