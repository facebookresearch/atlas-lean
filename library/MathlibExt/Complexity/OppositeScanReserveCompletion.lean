/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **A single completion count resolves a shared retry token after opposite priority scans.**
Three independent tasks succeed initially with interior probabilities $p,q,r$. The first
failed task in priority order receives the sole retry. Its task-specific conditional success
probability is strictly positive, at most one, and unchanged by the order or the entire
initial outcome vector. In forward and reverse orders observe how often each
named task is rescued, not how often it failed. Write $a,c$ for the two end tasks' rescue
rates when first; both lie strictly between zero and one. Write $u,v>0$ for their last-to-first
ratios (right and left end respectively), and $h>0,k$ for the middle rescue rates forward
and backward. The backward reading $k$ can be tested as an arbitrary real: compatibility
requires $ku=vh$, hence $k>0$. Its remaining freedom is **exactly** the closed
interval of middle initial success rates from $L=\max(u/(1-a),v/(1-c))$ to $U=u/(u+h)$;
a reversed interval means no fit. Given compatibility, adding the fraction that completes
all three tasks identifies all initial and retry probabilities. Its exact range is obtained
at $U$ and $L$, respectively, including endpoints where a retry is certain to work.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent finite-coordinate draws.
The shared retry resource and its completion band are derived here. -/
theorem opposite_scan_reserve_completion (a c u v h k : ℝ) (pa : a ∈ Ioo (0 : ℝ) 1)
    (pc : c ∈ Ioo (0 : ℝ) 1) (pu : 0 < u) (pv : 0 < v) (ph : 0 < h) :
    let L := max (u/(1-a)) (v/(1-c)); let U := u/(u+h)
    let fit := fun p q r x y z : ℝ => p∈Ioo (0:ℝ) 1 ∧ q∈Ioo (0:ℝ) 1 ∧ r∈Ioo (0:ℝ) 1 ∧
      x∈Ioc (0:ℝ) 1 ∧ y∈Ioc (0:ℝ) 1 ∧ z∈Ioc (0:ℝ) 1 ∧
      (1-p)*x=a ∧ r*q*((1-p)*x)=v*a ∧ p*((1-q)*y)=h ∧ r*((1-q)*y)=k ∧
      (1-r)*z=c ∧ p*q*((1-r)*z)=u*c
    let all := fun p q r x y z : ℝ => p*q*r+(1-p)*x*q*r+p*((1-q)*y)*r+p*q*((1-r)*z)
    let B := a*v+u*c; let T := v*(u+h)
    (∀ q : ℝ,(∃ p r x y z,fit p q r x y z) ↔ k*u=v*h ∧ q∈Icc L U) ∧
      (∀ q p r x y z,fit p q r x y z → p=u/q ∧ r=v/q ∧ x=a/(1-p) ∧ y=h/(p*(1-q)) ∧
        z=c/(1-r) ∧ all p q r x y z=B+T/q) ∧
      (∀ s : ℝ,(∃ p q r x y z,fit p q r x y z ∧ all p q r x y z=s) ↔
        k*u=v*h ∧ L≤U ∧ s∈Icc (B+T/U) (B+T/L)) := by
  intro L U fit all B T
  have da := sub_pos.mpr pa.2; have dc := sub_pos.mpr pc.2
  have pl : 0<L := (div_pos pu da).trans_le (le_max_left ..)
  have pup : 0<U := div_pos pu (add_pos pu ph)
  have uone : U<1 := (div_lt_one (add_pos pu ph)).mpr (lt_add_of_pos_right _ ph)
  have pt : 0<T := mul_pos pv (add_pos pu ph)
  have facts p q r x y z (f : fit p q r x y z) :
      (p*q=u ∧ r*q=v ∧ k*u=v*h) ∧ q∈Icc L U ∧ p=u/q ∧ r=v/q ∧ x=a/(1-p) ∧
        y=h/(p*(1-q)) ∧ z=c/(1-r) ∧ all p q r x y z=B+T/q := by
    obtain ⟨pp,qp,rp,px,py,pz,xa,va,hh,kk,zc,uc⟩ := f
    rw [xa] at va; rw [zc] at uc
    have left := mul_right_cancel₀ pc.1.ne' uc; have right := mul_right_cancel₀ pa.1.ne' va
    have yh : y*(p*(1-q))=h := by linear_combination hh
    have rel : k*u=v*h := by rw [←left,←right,←hh,←kk]; ring
    have lq : L≤q := by
      refine max_le ((div_le_iff₀ da).mpr ?_) ((div_le_iff₀ dc).mpr ?_)
      · rw [←left,←xa]; nlinarith only [mul_nonneg (mul_nonneg qp.1.le
          (sub_pos.mpr pp.2).le) (sub_nonneg.mpr px.2)]
      · rw [←right,←zc]; nlinarith only [mul_nonneg (mul_nonneg qp.1.le
          (sub_pos.mpr rp.2).le) (sub_nonneg.mpr pz.2)]
    have qu : q≤U := (le_div_iff₀ (add_pos pu ph)).mpr (by
      rw [←left,←hh]; nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg pp.1.le qp.1.le)
        (sub_pos.mpr qp.2).le) (sub_nonneg.mpr py.2)])
    refine ⟨⟨left,right,rel⟩,⟨lq,qu⟩,(eq_div_iff qp.1.ne').mpr left,
      (eq_div_iff qp.1.ne').mpr right,(eq_div_iff (sub_pos.mpr pp.2).ne').mpr (by linarith [xa]),
      (eq_div_iff (mul_pos pp.1 (sub_pos.mpr qp.2)).ne').mpr yh,
      (eq_div_iff (sub_pos.mpr rp.2).ne').mpr (by linarith [zc]),?_⟩
    dsimp only [all,B,T]; rw [xa,hh,zc,←left,←right]; field_simp [qp.1.ne']; ring
  have existsQ q : (∃ p r x y z,fit p q r x y z) ↔ k*u=v*h ∧ q∈Icc L U := by
    constructor
    · rintro ⟨p,r,x,y,z,f⟩; have e := facts _ _ _ _ _ _ f; exact ⟨e.1.2.2,e.2.1⟩
    · rintro ⟨eq,lq,qu⟩; have qp := pl.trans_le lq; have q1 := qu.trans_lt uone
      let p := u/q; let r := v/q; have pp : 0<p := div_pos pu qp; have rp : 0<r := div_pos pv qp
      have left : p*q=u := div_mul_cancel₀ _ qp.ne'; have right : r*q=v := div_mul_cancel₀ _ qp.ne'
      have pa' : p≤1-a := (div_le_iff₀ qp).mpr (by
        linarith only [(div_le_iff₀ da).mp ((le_max_left ..).trans lq)])
      have pc' : r≤1-c := (div_le_iff₀ qp).mpr (by
        linarith only [(div_le_iff₀ dc).mp ((le_max_right ..).trans lq)])
      have p1 : p<1 := by linarith only [pa',pa.1]
      have r1 : r<1 := by linarith only [pc',pc.1]
      have middle : h≤p*(1-q) := by
        apply (mul_le_mul_iff_left₀ qp).mp; have v := (le_div_iff₀ (add_pos pu ph)).mp qu
        rw [←left] at v; nlinarith only [v]
      let x := a/(1-p); let z := c/(1-r); let y := h/(p*(1-q))
      have ex : (1-p)*x=a := mul_div_cancel₀ _ (sub_pos.mpr p1).ne'
      have ez : (1-r)*z=c := mul_div_cancel₀ _ (sub_pos.mpr r1).ne'
      have ey : p*((1-q)*y)=h := by
        rw [←mul_assoc]; exact mul_div_cancel₀ _ (mul_pos pp (sub_pos.mpr q1)).ne'
      refine ⟨p,r,x,y,z,⟨pp,p1⟩,⟨qp,q1⟩,⟨rp,r1⟩,⟨div_pos pa.1 (sub_pos.mpr p1),
        (div_le_one (sub_pos.mpr p1)).mpr (by linarith only [pa'])⟩,⟨div_pos ph (mul_pos pp
        (sub_pos.mpr q1)),(div_le_one (mul_pos pp (sub_pos.mpr q1))).mpr middle⟩,
        ⟨div_pos pc.1 (sub_pos.mpr r1),(div_le_one (sub_pos.mpr r1)).mpr (by linarith only [pc'])⟩,
        ex,by rw [ex,right],ey,?_,ez,by rw [ez,left]⟩
      apply mul_right_cancel₀ pu.ne'; rw [eq,←ey,←left,←right]; ring
  refine ⟨existsQ,fun q p r x y z f => (facts _ _ _ _ _ _ f).2.2,?_⟩
  intro s; constructor
  · rintro ⟨p,q,r,x,y,z,f,rfl⟩; have e := facts _ _ _ _ _ _ f; obtain ⟨lq,qu⟩ := e.2.1
    rw [e.2.2.2.2.2.2.2]; refine ⟨e.1.2.2,lq.trans qu,?_,?_⟩
    · exact add_le_add_right (div_le_div_of_nonneg_left pt.le (pl.trans_le lq) qu) _
    · exact add_le_add_right (div_le_div_of_nonneg_left pt.le pl lq) _
  · rintro ⟨rel,lu,lo,hi⟩; have ps : 0<s-B := by linarith only [lo,div_pos pt pup]
    let q := T/(s-B); have qpos : 0<q := div_pos pt ps
    have lq : L≤q := (le_div_iff₀ ps).mpr (by
      have h : s-B≤T/L := by linarith only [hi]
      nlinarith only [(le_div_iff₀ pl).mp h])
    have qu : q≤U := (div_le_iff₀ ps).mpr (by
      have h : T/U≤s-B := by linarith only [lo]
      nlinarith only [(div_le_iff₀ pup).mp h])
    obtain ⟨p,r,x,y,z,f⟩ := (existsQ q).mpr ⟨rel,lq,qu⟩
    refine ⟨p,q,r,x,y,z,f,?_⟩; rw [(facts _ _ _ _ _ _ f).2.2.2.2.2.2.2]
    dsimp only [q]; field_simp [pt.ne',ps.ne']; ring

end MathlibExt.Probability
