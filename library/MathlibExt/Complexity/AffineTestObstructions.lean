/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset Set Filter
open scoped Topology BigOperators
noncomputable section

private lemma necessary {A : Type*} [Fintype A] (w X : A → ℝ) (law : ∑ i, w i = 1)
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : r < 1)
    (order : ∀ t : ℝ,(∑ i,w i*|1+t*r*X i|^q) ≤ (∑ i,w i*|1+t*X i|^p)^(q/p)) :
    (∑ i,w i*X i)=0 ∧ (0 < ∑ i,w i*(X i)^2 → (q-1)*r^2≤p-1) := by
  let m := ∑ i,w i*X i; let v := ∑ i,w i*(X i)^2
  let S (k s t : ℝ) := ∑ i,w i*(1+t*s*X i)^k
  let D (k s t : ℝ) := ∑ i,w i*(s*X i*k*(1+t*s*X i)^(k-1))
  have near (s : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0<1+t*s*X i := by
    rw [Filter.eventually_all]; intro i
    exact (show ContinuousAt (fun t : ℝ => 1+t*s*X i) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have first (k s t : ℝ) (h : ∀ i,0<1+t*s*X i) : HasDerivAt (S k s) (D k s t) t := by
    apply HasDerivAt.fun_sum; intro i _
    have H : HasDerivAt (fun z : ℝ => 1+z*s*X i) (s*X i) t := by
      simpa using (((hasDerivAt_id t).mul_const s).mul_const (X i)).const_add 1
    convert (H.rpow_const (p := k) (Or.inl (h i).ne')).const_mul (w i) using 1
  have val k s : S k s 0=1 := by simp [S,law]
  have grad k s : D k s 0=k*s*m := by
    simp only [D,m,zero_mul,add_zero,one_rpow,mul_one,mul_sum]
    apply sum_congr rfl; intro i _; ring
  have second k s : HasDerivAt (D k s) (k*(k-1)*s^2*v) 0 := by
    dsimp only [D,v]; rw [mul_sum]; apply HasDerivAt.fun_sum; intro i _
    have H : HasDerivAt (fun z : ℝ => 1+z*s*X i) (s*X i) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const s).mul_const (X i)).const_add 1
    convert ((H.rpow_const (p := k-1) (Or.inl (by norm_num))).const_mul (s*X i*k)).const_mul (w i)
      using 1; norm_num; ring
  let u := q/p; let F t := (S p 1 t)^u - S q r t
  have localmin : IsLocalMin F 0 := by
    filter_upwards [near r,near 1] with t tr t1; have H := order t
    simp_rw [abs_of_pos (tr _)] at H
    simp only [mul_one] at t1; simp_rw [abs_of_pos (t1 _)] at H
    change F 0 ≤ F t; simp only [F,val,one_rpow,sub_self,sub_nonneg]; simpa [S,u] using H
  let G t := D p 1 t*u*(S p 1 t)^(u-1)-D q r t
  have good : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (G t) t := by
    have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0<S p 1 t :=
      (first p 1 0 (by simp)).continuousAt.eventually (lt_mem_nhds (by rw [val]; norm_num))
    filter_upwards [near r,near 1,pos] with t tr t1 hs
    exact ((first p 1 t t1).rpow_const (Or.inl hs.ne')).sub (first q r t tr)
  have A0 := good.self_of_nhds
  have d0 := localmin.hasDerivAt_eq_zero A0
  have up : p*u=q := by dsimp only [u]; field_simp
  simp only [G,val,one_rpow,mul_one,grad] at d0
  have mm : m=0 := by
    by_contra hm
    have Z : (q*m)*(1-r)=0 := by linear_combination d0 - m*up
    exact (mul_ne_zero (mul_ne_zero hq.ne' hm) (sub_ne_zero.mpr hr.ne')) Z
  refine ⟨mm,?_⟩; intro vp
  have eG : deriv F =ᶠ[𝓝 0] G := good.mono fun _ h => h.deriv
  have gd : HasDerivAt G ((p-1-(q-1)*r^2)*q*v) 0 := by
    have A := (first p 1 0 (by simp)).rpow_const (p := u-1) (Or.inl (by rw [val]; norm_num))
    have d := (((second p 1).mul_const u).mul A).sub (second q r)
    simp only [val,grad,mm,mul_zero,mul_one,one_rpow,one_pow,zero_mul,add_zero] at d
    convert d using 1; linear_combination -(p-1)*v*up
  have der2 := (gd.congr_of_eventuallyEq eG).deriv
  by_contra! fail
  have neg : deriv (deriv F) 0 < 0 := by
    rw [der2]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hq) vp
  have max := isLocalMax_of_deriv_deriv_neg neg localmin.deriv_eq_zero A0.continuousAt
  have eq : F =ᶠ[𝓝 0] fun _ => F 0 := localmin.and max |>.mono fun _ ⟨l,h⟩ => le_antisymm h l
  have z := eq.deriv.deriv_eq; simp at z; linarith

/-- **Scaling, centering and noise restrictions for affine moment tests.**
Fix finite real exponents $1\le p\le q$, a finite full-support input law and $0\le r<1$.
Suppose all affine scores contract from $L^p$ to $L^q$ when their slope is multiplied by
$r$. Then the input has mean zero, rescaling the input preserves contraction, and so does
reducing $r$ within $[0,r]$. Moreover $r\|X\|_q\le\|X\|_p$; for nonzero inputs also
$(q-1)r^2\le p-1$, stated without division to include $p=q=1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 10.7(1–4), p. 288, and Exercises 9.9–9.11, pp. 271–272, for the
scaling, centering, monotonicity and necessary bounds. Proved here for finitely supported laws
with positive weights and finite real exponents $1\le p\le q$. The norm bound is stated in the
multiplied form $r\|X\|_q\le\|X\|_p$, and the bound $(q-1)r^2\le p-1$ is stated only for inputs
that are not identically zero. -/
theorem affine_test_obstructions {A : Type*} [Fintype A] (w X : A → ℝ) (hw : ∀ i, 0 < w i)
    (law : (∑ i, w i) = 1) (p q : ℝ) (hp : 1 ≤ p) (pq : p ≤ q) (r : Set.Ico (0 : ℝ) 1) :
    let N := fun (k : ℝ) (z : A → ℝ) => (∑ i, w i*|z i|^k)^(1/k)
    let HC := fun (s : ℝ) (Y : A → ℝ) => ∀ a b : ℝ,
      N q (fun i => a+s*b*Y i) ≤ N p (fun i => a+b*Y i)
    HC r X → (∑ i, w i*X i) = 0 ∧ (∀ c : ℝ, HC r (fun i => c*X i)) ∧
      (∀ s : Set.Icc (0 : ℝ) r, HC s X) ∧ (r:ℝ)*N q X ≤ N p X ∧
      ((∃ i, X i ≠ 0) → (q-1)*(r:ℝ)^2 ≤ p-1) := by
  intro N HC hyp; have pp := zero_lt_one.trans_le hp; have qp := pp.trans_le pq
  have non (k : ℝ) (z : A → ℝ) : 0≤∑ i,w i*|z i|^k :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (abs_nonneg _) _)
  have order a b : (∑ i,w i*|a+(r:ℝ)*b*X i|^q)≤(∑ i,w i*|a+b*X i|^p)^(q/p) := by
    have h := rpow_le_rpow (rpow_nonneg (non ..) _) (hyp a b) qp.le
    dsimp only [N] at h
    rw [one_div,rpow_inv_rpow (non ..) qp.ne', ← rpow_mul (non ..),show 1/p*q=q/p by ring] at h
    exact h
  have key := necessary w X law p q r pp qp r.property.2
    (fun t => by simpa [mul_comm t (r:ℝ)] using order 1 t)
  have mc := key.1
  refine ⟨mc,?_,?_,?_,?_⟩
  · intro c a b; convert hyp a (b*c) using 1 <;> congr 1 <;> funext i <;> ring
  · intro s a b; by_cases z : (r:ℝ)=0
    · have zz : (s:ℝ)=0 := le_antisymm (s.property.2.trans_eq z) s.property.1
      simpa [zz,z] using hyp a b
    let u := (s:ℝ)/r; have u0 : 0≤u := div_nonneg s.property.1 r.property.1
    have u1 : u≤1 := (div_le_one (lt_of_le_of_ne r.property.1 (Ne.symm z))).mpr s.property.2
    let φ := fun t : ℝ => |t|^q
    have cv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ,?_⟩; intro x _ y _ a b ha hb hab
      change |a*x+b*y|^q≤a*|x|^q+b*|y|^q
      have h := abs_add_le (a*x) (b*y); rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
      exact (rpow_le_rpow (abs_nonneg _) h qp.le).trans
        ((convexOn_rpow (hp.trans pq)).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)
    let Y i := a+(r:ℝ)*b*X i
    have j := cv.map_sum_le (t := univ) (p := Y) (fun i _ => (hw i).le) law (fun _ _ => mem_univ _)
    have mean : (∑ i,w i*Y i)=a := by
      dsimp [Y]; simp [mul_add,sum_add_distrib,mul_left_comm (w _) ((r:ℝ)*b),
        ← mul_sum, ← sum_mul,law,mc]
    simp only [smul_eq_mul,mean] at j
    have H i := cv.2 (mem_univ a) (mem_univ (Y i)) (sub_nonneg.mpr u1) u0 (show 1-u+u=1 by ring)
    have mix i : (1-u)*a+u*Y i=a+s*b*X i := by dsimp [u,Y]; field_simp; ring
    have E := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (H i) (hw i).le
    simp only [smul_eq_mul,mul_add,mul_left_comm (w _) u,sum_add_distrib, ← mul_sum,mix] at E
    have K : (∑ i,w i*((1-u)*φ a))=(1-u)*φ a := by rw [← sum_mul,law,one_mul]
    have bound := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr u1)
    apply le_trans _ (hyp a b); apply rpow_le_rpow (non ..) _ (one_div_pos.mpr qp).le
    change (∑ i,w i*φ (a+s*b*X i))≤∑ i,w i*φ (Y i); linarith only [E,K,bound]
  · have H := hyp 0 1; dsimp only [N] at H ⊢
    simp only [zero_add,mul_one,one_mul,abs_mul,abs_of_nonneg r.property.1,
      mul_rpow r.property.1 (abs_nonneg _),mul_left_comm (w _) ((r:ℝ)^q), ← mul_sum,
      mul_rpow (rpow_nonneg r.property.1 _) (non ..),one_div,
      rpow_rpow_inv r.property.1 qp.ne'] at H
    simpa only [one_div] using H
  · rintro ⟨i,ne⟩; apply key.2; apply sum_pos'
    exacts [fun i _ => mul_nonneg (hw i).le (sq_nonneg _),
      ⟨i,mem_univ i,mul_pos (hw i) (sq_pos_of_ne_zero ne)⟩]

end
end MathlibExt.Complexity
