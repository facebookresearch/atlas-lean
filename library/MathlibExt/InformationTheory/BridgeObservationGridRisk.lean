/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace InformationTheory
open Finset MeasureTheory

/-- **Interpolation between neighboring Wiener observations and optimal grid spacing.**
Let $I$ and $O$ be finite sets, let $Y_i$ ($i\in I$, at times $s_i$) and $X$ be real
functions on $O$, and write $\langle f,g\rangle=\sum_{o} w_o f(o)g(o)$ for real weights $w$.
Assume the Wiener second moments $\langle Y_i,Y_j\rangle=\min(s_i,s_j)$,
$\langle X,Y_i\rangle=\min(t,s_i)$ and $\langle X,X\rangle=t$, where $s_a<s_b$, no $s_i$ lies
strictly between them, and $t\in[s_a,s_b]$. The linear interpolation $m$ of $Y_a,Y_b$ at $t$ has
error $\langle X-m,X-m\rangle=(t-s_a)(s_b-t)/(s_b-s_a)$, and every linear combination $z$ of the
$Y_i$ satisfies $\langle X-z,X-z\rangle=\langle X-m,X-m\rangle+\langle m-z,m-z\rangle$. As a
function of $t$, this error formula integrates to $(s_b-s_a)^2/6$ over $[s_a,s_b]$. For gap
lengths $g_0,\dots,g_n$ with mean $u$, $\sum_i g_i^2/6=(n+1)u^2/6+\sum_i(g_i-u)^2/6$: at fixed
total length, the excess over equal spacing is one sixth of the sum of squared deviations.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 418 (Wiener covariance).
Proved here: the interpolation loss decomposition and integrated grid-design excess.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bridge_observation_grid_risk {I O : Type*} [Fintype I] [Fintype O]
    (w : O → ℝ) (s : I → ℝ) (Y : I → O → ℝ) (X : O → ℝ) (a b : I) (t : ℝ)
    (gap : s a < s b) (inside : t ∈ Set.Icc (s a) (s b))
    (outside : ∀ i, s i ≤ s a ∨ s b ≤ s i) :
    let dot := fun (f g : O → ℝ) => ∑ o,w o*f o*g o
    (∀ i j,dot (Y i) (Y j)=min (s i) (s j)) → (∀ i,dot X (Y i)=min t (s i)) → dot X X=t →
      let D := s b-s a
      let m := fun o => (s b-t)/D*Y a o+(t-s a)/D*Y b o
      let r := fun o => X o-m o
      dot r r=(t-s a)*(s b-t)/D ∧
      (∀ c : I → ℝ,let z := fun o => ∑ i,c i*Y i o
        dot (fun o => X o-z o) (fun o => X o-z o)=
          dot r r+dot (fun o => m o-z o) (fun o => m o-z o)) ∧
      (∫ x in s a..s b,(x-s a)*(s b-x)/D)=D^2/6 ∧
      ∀ (n : ℕ) (g : Fin (n+1) → ℝ), let u := (∑ i,g i)/(n+1:ℕ)
        (∑ i,(g i)^2/6)=((n+1:ℕ):ℝ)*u^2/6+(∑ i,(g i-u)^2)/6 := by
  intro dot cov cross var D m r
  have den : D≠0 := (sub_pos.mpr gap).ne'
  let A := (s b-t)/D; let B := (t-s a)/D
  have mix : A+B=1 := by dsimp only [A,B,D]; field_simp [(sub_pos.mpr gap).ne']; ring
  have atTime : A*s a+B*s b=t := by dsimp only [A,B,D]; field_simp [(sub_pos.mpr gap).ne']; ring
  have ort i : dot r (Y i)=0 := by
    have pt o : w o*r o*Y i o=w o*X o*Y i o-A*(w o*Y a o*Y i o)-B*(w o*Y b o*Y i o) := by
      dsimp only [r,m,A,B]; ring
    dsimp only [dot]; simp_rw [pt,sum_sub_distrib,←mul_sum]
    change dot X (Y i)-A*dot (Y a) (Y i)-B*dot (Y b) (Y i)=0; rw [cross,cov,cov]
    rcases outside i with l|h
    · rw [min_eq_right (l.trans inside.1),min_eq_right l,min_eq_right (l.trans gap.le)]
      linear_combination -(s i)*mix
    · rw [min_eq_left (inside.2.trans h),min_eq_left (gap.le.trans h),min_eq_left h]
      linarith only [atTime]
  have rm : dot r m=0 := by
    have pt o : w o*r o*m o=A*(w o*r o*Y a o)+B*(w o*r o*Y b o) := by dsimp only [m,A,B]; ring
    dsimp only [dot]; simp_rw [pt,sum_add_distrib,←mul_sum]; change A*dot r (Y a)+B*dot r (Y b)=0
    rw [ort,ort]; ring
  have rx : dot r X=(t-s a)*(s b-t)/D := by
    have pt o : w o*r o*X o=w o*X o*X o-A*(w o*X o*Y a o)-B*(w o*X o*Y b o) := by
      dsimp only [r,m,A,B]; ring
    dsimp only [dot]; simp_rw [pt,sum_sub_distrib,←mul_sum]
    change dot X X-A*dot X (Y a)-B*dot X (Y b)=_
    rw [var,cross,cross,min_eq_right inside.1,min_eq_left inside.2]
    dsimp only [A,B,D]; field_simp [(sub_pos.mpr gap).ne']; ring
  have base : dot r r=(t-s a)*(s b-t)/D := by
    have pt o : w o*r o*r o=w o*r o*X o-w o*r o*m o := by dsimp only [r]; ring
    dsimp only [dot]; simp_rw [pt,sum_sub_distrib]; change dot r X-dot r m=_; rw [rx,rm,sub_zero]
  refine ⟨base,?_,?_,?_⟩
  · intro c z; have rz : dot r z=0 := by
      dsimp only [dot,z]
      simp_rw [mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun o i => w o*r o*(c i*Y i o))]
      apply sum_eq_zero; intro i _; have eq o : w o*r o*(c i*Y i o)=c i*(w o*r o*Y i o) := by ring
      simp_rw [eq,←mul_sum]; change c i*dot r (Y i)=0; rw [ort,mul_zero]
    have pt o : w o*(X o-z o)*(X o-z o)=w o*r o*r o+w o*(m o-z o)*(m o-z o)+
        2*(w o*r o*m o-w o*r o*z o) := by dsimp only [r]; ring
    dsimp only [dot]; simp_rw [pt,sum_add_distrib,←mul_sum,sum_sub_distrib];
    change _+_+2*(dot r m-dot r z)=_; rw [rm,rz]; ring
  · let f := fun x : ℝ => (x-s a)^2/2-(x-s a)^3/(3*D)
    have der x : HasDerivAt f ((x-s a)*(s b-x)/D) x := by
      have e := ((((hasDerivAt_id x).sub_const (s a)).pow 2).div_const 2).sub
        ((((hasDerivAt_id x).sub_const (s a)).pow 3).div_const (3*D))
      convert e using 1 <;> first | rfl | dsimp [D]; field_simp [(sub_pos.mpr gap).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp only [f,D]; field_simp [(sub_pos.mpr gap).ne']; ring
  · intro n g u; have sum : (∑ i,g i)=((n+1:ℕ):ℝ)*u := by dsimp only [u]; field_simp
    have pt i : (g i-u)^2=(g i)^2-2*u*g i+u^2 := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,sum,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin,←sum_div]; ring

end InformationTheory
