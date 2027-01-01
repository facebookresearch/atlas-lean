/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **At one mean angle the least Gaussian magnitude reading changes from pure to mixed.**
There are finitely many hidden correlation classes. In each class $(X,Y)$ is jointly Gaussian
with zero means, unit variances and correlation $\sin x$, where $0\le x\le\pi/2$. The readings
are $(\pi/2)E[\operatorname{sgn}X\operatorname{sgn}Y]$, which is the mean angle, and
$(\pi/2)E|XY|$, which is the average of $F(x)=\cos x+x\sin x$. At fixed mean the least possible
second reading is $F$ up to an interior angle, then the line from that angle to the
perfect-correlation end. At interior means above the threshold the unique optimal support is the
contact and the perfect class, and a pure class gives strictly too large a magnitude reading.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite averaging over the hidden
correlation class. The sign-and-magnitude mixture threshold is proved here. -/
theorem gaussian_angle_mix_detection :
    let L := π/2; let F := fun x : ℝ => cos x+x*sin x; let g := fun x : ℝ => x*cos x
    ∃ t∈Ioo (0:ℝ) L,F L=F t+(L-t)*g t ∧
      (∀ x∈Ioo (0:ℝ) L,F L=F x+(L-x)*g x → x=t) ∧
      ∀ {I : Type*} [Fintype I] (p y : I → ℝ),(∀ i,0<p i ∧ y i∈Icc (0:ℝ) L) →
        (∑ i,p i)=1 → let m := ∑ i,p i*y i
        let val := ∑ i,p i*F (y i)
        (m≤t → F m≤val ∧ (val=F m ↔ ∀ i,y i=m)) ∧
          (t<m → F t+(m-t)*g t≤val ∧ (val=F t+(m-t)*g t ↔ ∀ i,y i=t ∨ y i=L)) := by
  intro L F g; let h := fun x : ℝ => cos x-x*sin x
  let H := fun x : ℝ => F L-F x-(L-x)*g x
  have pos : 0<L := half_pos pi_pos
  have f' x : HasDerivAt F (g x) x := by
    convert (hasDerivAt_cos x).add ((hasDerivAt_id x).mul (hasDerivAt_sin x)) using 1 <;>
      first | rfl | (dsimp [F,g]; ring)
  have g' x : HasDerivAt g (h x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_cos x) using 1 <;> first | rfl | (dsimp [g,h]; ring)
  have H' x : HasDerivAt H (-(L-x)*h x) x := by
    convert ((hasDerivAt_const x (F L)).sub (f' x)).sub (((hasDerivAt_const x L).sub
      (hasDerivAt_id x)).mul (g' x)) using 1 <;>
      first | rfl | (dsimp [H]; ring)
  have hc : Continuous h := by dsimp only [h]; fun_prop
  have hanti : StrictAntiOn h (Icc 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc.continuousOn; rw [interior_Icc]; intro x hx
    have d : HasDerivAt h (-2*sin x-x*cos x) x := by
      convert (hasDerivAt_cos x).sub ((hasDerivAt_id x).mul (hasDerivAt_sin x)) using 1 <;>
        first | rfl | (dsimp [h]; ring)
    rw [d.deriv]
    have si := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by dsimp only [L]; linarith only [pi_pos]))
    have co := cos_pos_of_mem_Ioo ⟨by linarith only [hx.1,pi_pos],hx.2⟩
    nlinarith only [si,mul_nonneg hx.1.le co.le]
  have hlo : 0<h 0 := by norm_num [h]
  have hhi : h L<0 := by simp [h,L,pi_pos]
  obtain ⟨c,hc',ec⟩ := intermediate_value_Icc' pos.le hc.continuousOn (show (0:ℝ)∈Icc (h L)
    (h 0) from ⟨hhi.le,hlo.le⟩)
  have cp := lt_of_le_of_ne hc'.1 (fun eq => hlo.ne' (eq ▸ ec))
  have cL := lt_of_le_of_ne hc'.2 (fun eq => hhi.ne (eq ▸ ec))
  have inc : StrictMonoOn g (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun x _ =>
      (g' x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx; rw [(g' x).deriv,←ec]; exact hanti ⟨hx.1.le,hx.2.le.trans hc'.2⟩ hc' hx.2
  have dec : StrictAntiOn g (Icc c L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun x _ =>
      (g' x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx; rw [(g' x).deriv,←ec]; exact hanti hc' ⟨hc'.1.trans hx.1.le,hx.2.le⟩ hx.1
  have lin x y (l : x<y) : ∃ z∈Set.Ioo x y,F y-F x=g z*(y-x) := by
    obtain ⟨z,h,e⟩ := exists_hasDerivAt_eq_slope F g l (fun v _ =>
      (f' v).continuousAt.continuousWithinAt) (fun v _ => f' v)
    exact ⟨z,h,((eq_div_iff (sub_pos.mpr l).ne').mp e).symm⟩
  have Hlo : 0<H 0 := by dsimp [H,F,g,L]; norm_num; linarith only [pi_gt_three]
  have Hright x (lower : c≤x) (upper : x<L) : H x<0 := by
    obtain ⟨z,h,e⟩ := lin x L upper; have d := dec ⟨lower,upper.le⟩ ⟨lower.trans h.1.le,h.2.le⟩ h.1
    dsimp only [H]; linarith only [e,mul_lt_mul_of_pos_right d (sub_pos.mpr upper)]
  have Hdec : StrictAntiOn H (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun x _ =>
      (H' x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx; rw [(H' x).deriv]; have v := hanti ⟨hx.1.le,hx.2.le.trans hc'.2⟩ hc' hx.2
    rw [ec] at v; exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hx.2.trans cL))) v
  obtain ⟨t,ct,e⟩ := intermediate_value_Icc' cp.le (fun x _ =>
    (H' x).continuousAt.continuousWithinAt)
    (show (0:ℝ)∈Icc (H c) (H 0) from ⟨(Hright c le_rfl cL).le,Hlo.le⟩)
  have tp := lt_of_le_of_ne ct.1 (fun z => Hlo.ne' (z ▸ e))
  have tc := lt_of_le_of_ne ct.2 (fun z => (Hright c le_rfl cL).ne (z ▸ e))
  let gapAt :=  fun x y => F y-F x-(y-x)*g x
  have left x y (hx : x∈Icc 0 c) (hy : y∈Icc 0 c) (ne : x≠y) : 0<gapAt x y := by
    rcases lt_or_gt_of_ne ne with l|l
    · obtain ⟨z,m,id⟩ := lin x y l; have h := inc hx ⟨hx.1.trans m.1.le,m.2.le.trans hy.2⟩ m.1
      dsimp only [gapAt]; linarith only [id,mul_lt_mul_of_pos_right h (sub_pos.mpr l)]
    · obtain ⟨z,m,id⟩ := lin y x l; have h := inc ⟨hy.1.trans m.1.le,m.2.le.trans hx.2⟩ hx m.2
      dsimp only [gapAt]; linarith only [id,mul_lt_mul_of_pos_right h (sub_pos.mpr l)]
  have contact y (hy : y∈Icc 0 L) : 0≤gapAt t y ∧ (gapAt t y=0 ↔ y=t ∨ y=L) := by
    by_cases a : y=t ∨ y=L
    · rcases a with rfl|rfl
      · simp [gapAt]
      · have z : gapAt t L=0 := e
        simp [z]
    have strict : 0<gapAt t y := by
      by_cases le : y≤c
      · exact left _ _ ct ⟨hy.1,le⟩ (fun eq => a (Or.inl eq.symm))
      have cy := lt_of_not_ge le; have yl := lt_of_le_of_ne hy.2 (fun eq => a (Or.inr eq))
      by_cases cut : g y<g t
      · obtain ⟨z,m,id⟩ := lin y L yl; have l := dec ⟨cy.le,yl.le⟩ ⟨cy.le.trans m.1.le,m.2.le⟩ m.1
        dsimp only [H] at e; dsimp only [gapAt]
        linarith only [id,e,mul_lt_mul_of_pos_right (l.trans cut) (sub_pos.mpr yl)]
      · obtain ⟨z,m,id⟩ := lin c y cy; have l := dec ⟨m.1.le,m.2.le.trans hy.2⟩ ⟨cy.le,hy.2⟩ m.2
        have b := left t c ct ⟨cp.le,le_rfl⟩ tc.ne; dsimp only [gapAt] at *
        linarith only [id,b,mul_lt_mul_of_pos_right ((le_of_not_gt cut).trans_lt l)
          (sub_pos.mpr cy)]
    exact ⟨strict.le,by simp [strict.ne',a]⟩
  refine ⟨t,⟨tp,tc.trans cL⟩,by dsimp only [H] at e; linarith only [e],?_,?_⟩
  · intro x hx eq; have z : H x=0 := by dsimp only [H]; linarith only [eq]
    by_cases l : x≤c
    · exact Hdec.injOn ⟨hx.1.le,l⟩ ct (z.trans e.symm)
    exact ((Hright x (le_of_not_ge l) hx.2).ne z).elim
  · intro I _ p y pos mass m val
    have gap x : val-(F x+(m-x)*g x)=∑ i,p i*gapAt x (y i) := by
      have id i : p i*gapAt x (y i)=p i*F (y i)-g x*(p i*y i)-(F x-x*g x)*p i := by
        dsimp only [gapAt]; ring
      simp_rw [id,sum_sub_distrib,←mul_sum,mass,mul_one]; dsimp only [m,val]; ring
    have price x (ok : ∀ i,0≤gapAt x (y i)) : F x+(m-x)*g x≤val ∧
        (val=F x+(m-x)*g x ↔ ∀ i,gapAt x (y i)=0) := by
      have nn i := mul_nonneg (pos i).1.le (ok i); have d := gap x
      constructor
      · linarith only [sum_nonneg (s := univ) (fun i _ => nn i),d]
      · constructor
        · intro eq i; have c := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
          exact (mul_eq_zero.mp (le_antisymm (by linarith only [eq,d,c]) (nn i))).resolve_left
            (pos i).1.ne'
        · intro all; rw [sum_eq_zero (fun i _ => by rw [all,mul_zero])] at d; linarith only [d]
    constructor
    · intro mt; have mp : 0≤m := sum_nonneg fun i _ => mul_nonneg (pos i).1.le (pos i).2.1
      have s i : 0≤gapAt m (y i) := by
        by_cases eq : y i=m
        · simp [eq,gapAt]
        by_cases lt : y i≤c
        · exact (left _ _ ⟨mp,mt.trans ct.2⟩ ⟨(pos i).2.1,lt⟩ (Ne.symm eq)).le
        rcases lt_or_eq_of_le mt with l|rfl
        · have z := left m t ⟨mp,mt.trans ct.2⟩ ct l.ne; have b := (contact _ (pos i).2).1
          have k := inc ⟨mp,mt.trans ct.2⟩ ct l; dsimp only [gapAt] at *
          linarith only [z,b,mul_nonneg (sub_nonneg.mpr (ct.2.trans (le_of_not_ge lt)))
            (sub_nonneg.mpr k.le)]
        · exact (contact _ (pos i).2).1
      have d := price m s; simp only [sub_self,zero_mul,add_zero] at d; refine ⟨d.1,?_⟩; constructor
      · intro eq i; have all := d.2.mp eq
        have upper j : m≤y j := by
          by_contra! l
          exact (left m _ ⟨mp,mt.trans ct.2⟩ ⟨(pos j).2.1,l.le.trans (mt.trans ct.2)⟩ l.ne').ne'
            (all j)
        have zero : (∑ j,p j*(y j-m))=0 := by
          simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul]; change m-m=0; ring
        have nn j := mul_nonneg (pos j).1.le (sub_nonneg.mpr (upper j))
        have c := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
        rw [zero] at c
        exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm c (nn i))).resolve_left (pos i).1.ne')
      · intro all; apply d.2.mpr; intro i; simp [gapAt,all]
    · intro _; have q := price t (fun i => (contact _ (pos i).2).1)
      exact ⟨q.1,q.2.trans (forall_congr' fun i => (contact _ (pos i).2).2)⟩

end MathlibExt.Probability
