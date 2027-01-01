/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set Real

/-- **Bounded residual correlation gives a sharp interval for the variance of a shared signal.**
Two proxies have variances $a,b$ and covariance $c$, with $0<c<\min(a,b)$. Both contain the
same signal, independent of their errors, but the errors' correlation may range from $-r$ to
$r$, $0<r<1$. The feasible signal variances form one closed interval with computable ends.
Its lower end is zero exactly when the observed covariance is small enough to be explained
by the residuals alone. Every point of the interval has an explicit three-factor realization;
the diagonal residual variances are positive even at the upper end.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667 (covariance modelling).
Proved here: the variance interval and factor realization under a residual correlation budget.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bounded_error_correlation_signal_range (a b c r : ℝ) (cp : 0 < c)
    (ca : c < a) (cb : c < b) (hr : r ∈ Ioo 0 1) :
    let k := 1-r^2; let m := (2*c-r^2*(a+b))/(2*k)
    let H := sqrt (m^2-(c^2-r^2*a*b)/k); let L := max 0 (m-H); let U := m+H
    let fits := fun s : ℝ => ∃ u v z : ℝ,0≤s ∧ 0<u ∧ 0≤z ∧ s+u^2=a ∧
      s+v^2+z^2=b ∧ s+u*v=c ∧ (u*v)^2≤r^2*u^2*(v^2+z^2)
    L<c ∧ c<U ∧ U<min a b ∧ (∀ s : ℝ,fits s ↔ s∈Icc L U) ∧
      (L=0 ↔ c^2≤r^2*a*b) := by
  intro k m H L U fits
  let Q := fun s : ℝ => (c-s)^2-r^2*(a-s)*(b-s)
  have kp : 0<k := by
    dsimp only [k]; nlinarith only [mul_pos (sub_pos.mpr hr.2) (by linarith only [hr.1] : 0<1+r)]
  have mc : 2*k*m=2*c-r^2*(a+b) := by dsimp only [m]; field_simp
  have vertex s : Q s=k*((s-m)^2-m^2)+(c^2-r^2*a*b) := by
    have kk : k=1-r^2 := rfl
    dsimp only [Q]; linear_combination s*mc-s^2*kk
  have qc : Q c<0 := by
    dsimp only [Q]; rw [sub_self,zero_pow (by decide : 2≠0),zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos hr.1) (sub_pos.mpr ca)) (sub_pos.mpr cb))
  have rad : 0<m^2-(c^2-r^2*a*b)/k := by
    apply sub_pos.mpr; rw [div_lt_iff₀ kp]; rw [vertex] at qc
    nlinarith only [qc,mul_nonneg kp.le (sq_nonneg (c-m))]
  have hh : H^2=m^2-(c^2-r^2*a*b)/k := sq_sqrt rad.le
  have full s : Q s=k*((s-m)^2-H^2) := by rw [vertex,hh]; field_simp; ring
  have hp : 0<H := sqrt_pos.mpr rad
  have band s : Q s≤0 ↔ m-H≤s ∧ s≤U := by
    rw [full,show k*((s-m)^2-H^2)≤0 ↔ (s-m)^2-H^2≤0 by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ kp : k*((s-m)^2-H^2)≤k*0 ↔ _),
      sub_nonpos,sq_le_sq,abs_of_nonneg hp.le,abs_le]
    dsimp only [U]; constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
  have below : |c-m|<H := by
    rw [full] at qc; apply (sq_lt_sq₀ (abs_nonneg _) hp.le).mp; rw [sq_abs]
    exact sub_neg.mp (neg_of_mul_neg_right qc kp.le)
  have inner := abs_lt.mp below
  have lc : L<c := max_lt cp (by linarith only [inner.1])
  have cu : c<U := by dsimp only [U]; linarith only [inner.2]
  have beyond (x : ℝ) (cx : c<x) (q : 0<Q x) : U<x := by
    by_contra! low; exact q.not_ge ((band x).mpr ⟨by linarith only [inner.1,cx],low⟩)
  have ua := beyond a ca (by
    dsimp only [Q]; rw [sub_self,mul_zero,zero_mul,sub_zero]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ca.ne))
  have ub := beyond b cb (by
    dsimp only [Q]; rw [sub_self,mul_zero,sub_zero]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr cb.ne))
  have crit s : fits s ↔ 0≤s ∧ Q s≤0 := by
    constructor
    · rintro ⟨u,v,z,sz,_,_,ea,eb,ec,bd⟩; refine ⟨sz,?_⟩
      dsimp only [Q]; rw [←ec,←eb,←ea]; nlinarith only [bd]
    · rintro ⟨sz,bound⟩; have sb := (band s).mp bound
      have al := sb.2.trans_lt ua; have bl := sb.2.trans_lt ub
      let u := sqrt (a-s); have up : 0<u := sqrt_pos.mpr (sub_pos.mpr al)
      have uu : u^2=a-s := sq_sqrt (sub_nonneg.mpr al.le)
      let v := (c-s)/u; have uv : u*v=c-s := by dsimp only [v]; field_simp
      have vv : v^2≤b-s := by
        have bd : (c-s)^2≤r^2*(a-s)*(b-s) := sub_nonpos.mp bound
        have less : r^2*(a-s)*(b-s)≤(a-s)*(b-s) := by
          have prod := mul_nonneg kp.le (mul_nonneg (sub_nonneg.mpr al.le) (sub_nonneg.mpr bl.le))
          dsimp only [k] at prod; linarith only [prod]
        rw [←uv,mul_pow,←uu] at bd; rw [←uu] at less
        exact (mul_le_mul_iff_right₀ (sq_pos_of_pos up)).mp (bd.trans less)
      let z := sqrt (b-s-v^2); have zz : z^2=b-s-v^2 := sq_sqrt (by linarith only [vv])
      refine ⟨u,v,z,sz,up,sqrt_nonneg _,by linarith only [uu],by linarith only [zz],
        by linarith only [uv],?_⟩
      rw [uv,uu,zz]; dsimp only [Q] at bound; linarith only [bound]
  refine ⟨lc,cu,lt_min ua ub,?_,?_⟩
  · intro s; rw [crit,band]
    change (0≤s ∧ m-H≤s ∧ s≤U) ↔ max 0 (m-H)≤s ∧ s≤U; rw [max_le_iff,and_assoc]
  · have e := (band 0); have q : Q 0=c^2-r^2*a*b := by simp [Q]
    dsimp only [L]; rw [max_eq_left_iff]; constructor
    · intro z; have ok := e.mpr ⟨z,(cp.trans cu).le⟩; rw [q] at ok; exact sub_nonpos.mp ok
    · intro z; exact (e.mp (q ▸ sub_nonpos.mpr z)).1

end InformationTheory
