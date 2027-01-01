/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Optimal shared-control allocation for treatment contrasts with unequal tolerances.**
A control with variance coefficient $b>0$ and a nonempty finite set of treatments with positive
coefficients $a_i$ receive positive fractions of one budget. The contrast variances
are $b/s+a_i/x_i$, with control share $s$, and are compared to positive tolerances
$t_i$. The least common multiplier of the tolerances is $M=b/z+\sum_i a_i/(t_i-z)$,
where $0<z<\min t_i$ uniquely solves $\sum_i a_i(z/(t_i-z))^2=b$. The only allocation
meeting this price gives $s=b/(zM)$ and $x_i=a_i/((t_i-z)M)$, and every contrast binds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite product laws. The allocation
equalizing all scaled treatment-versus-control contrast variances for independent arm
estimates is proved here. -/
theorem shared_control_contrast_allocation {I : Type*} [Fintype I] (a t : I → ℝ)
    (pa : ∀ i, 0 < a i) (pt : ∀ i, 0 < t i) (j : I) (least : ∀ i, t j ≤ t i)
    (b : ℝ) (pb : 0 < b) :
    let J := Set.Ioo 0 (t j)
    let F := fun z => b/z+∑ i,a i/(t i-z)
    let S := fun z => ∑ i,a i*(z/(t i-z))^2
    let ok := fun (M s : ℝ) (x : I → ℝ) => 0<s ∧ (∀ i,0<x i) ∧ s+(∑ i,x i)=1 ∧
      ∀ i,b/s+a i/x i≤M*t i
    ∃ z∈J,S z=b ∧ (∀ y∈J,S y=b ↔ y=z) ∧
      ((∃ s x,ok (F z) s x) ∧ ∀ M s x,ok M s x → F z≤M ∧
        (F z=M ↔ s=b/(z*M) ∧ ∀ i,x i=a i/((t i-z)*M))) := by
  classical
  intro J F S ok
  have den z (hz : z<t j) i : 0<t i-z := sub_pos.mpr (hz.trans_le (least i))
  have mono : StrictMonoOn S (Set.Ico 0 (t j)) := by
    intro x hx y hy xy
    have point i : a i*(x/(t i-x))^2<a i*(y/(t i-y))^2 := by
      apply mul_lt_mul_of_pos_left _ (pa i); apply (sq_lt_sq₀ (div_nonneg hx.1 (den _ hx.2 _).le)
        (div_nonneg hy.1 (den _ hy.2 _).le)).mpr
      apply (div_lt_div_iff₀ (den _ hx.2 _) (den _ hy.2 _)).mpr
      nlinarith only [mul_lt_mul_of_pos_left xy (pt i)]
    exact sum_lt_sum (fun i _ => (point i).le) ⟨j,mem_univ _,point j⟩
  let d := Real.sqrt (b/a j); have pd : 0<d := Real.sqrt_pos.mpr (div_pos pb (pa _))
  let H := t j*d/(1+d); have hD : 0<1+d := by positivity
  have H0 : 0<H := div_pos (mul_pos (pt j) pd) hD
  have H1 : H<t j := (div_lt_iff₀ hD).mpr (by linarith only [pt j])
  have high : b≤S H := by
    have q : H/(t j-H)=d := by
      apply (div_eq_iff (den H H1 j).ne').mpr; dsimp only [H]; field_simp [hD.ne']; ring
    have e : a j*(H/(t j-H))^2=b := by
      rw [q,Real.sq_sqrt (div_pos pb (pa _)).le]; field_simp [(pa j).ne']
    exact e.ge.trans (single_le_sum (fun i _ => mul_nonneg (pa i).le (sq_nonneg (H/(t i-H))))
      (mem_univ j))
  have cont : ContinuousOn S (Set.Icc 0 H) := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.mul; apply ContinuousOn.pow
    exact continuousOn_id.div (by fun_prop) (fun x hx => (den x (hx.2.trans_lt H1) i).ne')
  have zero : S 0=0 := by simp [S]
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc H0.le cont ⟨zero.trans_le pb.le,high⟩
  have pz : 0<z := hz.1.lt_of_ne (by intro h; rw [←h,zero] at eq; linarith only [pb,eq])
  have zj : z<t j := hz.2.trans_lt H1; have zJ : z∈J := ⟨pz,zj⟩
  have fpos y (hy : y∈J) : 0<F y := add_pos_of_pos_of_nonneg (div_pos pb hy.1)
    (sum_nonneg (fun i _ => (div_pos (pa i) (den _ hy.2 i)).le))
  have bal : b/z^2=∑ i,a i/(t i-z)^2 := by
    apply (div_eq_iff (sq_pos_of_pos pz).ne').mpr; rw [←eq,sum_mul]; apply sum_congr rfl; intro i _
    rw [div_pow]; ring
  have min y (hy : y∈J) : F z≤F y ∧ (F z=F y ↔ y=z) := by
    have cell i : a i/(t i-y)-a i/(t i-z)-(y-z)*(a i/(t i-z)^2)=
        (y-z)^2*(a i/((t i-z)^2*(t i-y))) := by
      field_simp [(den _ zj i).ne',(den _ hy.2 i).ne']; ring
    have e0 : b/y-b/z+(y-z)*(b/z^2)=(y-z)^2*b/(z^2*y) := by field_simp [pz.ne',hy.1.ne']; ring
    have v := sum_congr (s₁ := Finset.univ) rfl (fun i _ => cell i)
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←bal] at v
    have nn := sum_nonneg (s := Finset.univ) (fun i _ => (div_pos (pa i)
      (mul_pos (sq_pos_of_pos (den _ zj i)) (den _ hy.2 i))).le)
    by_cases same : y=z; · simp [same]
    have diff := sq_pos_of_ne_zero (sub_ne_zero.mpr same)
    have p := div_pos (mul_pos diff pb) (mul_pos (sq_pos_of_pos pz) hy.1)
    have lt : F z<F y := by dsimp only [F]; linarith only [e0,v,p,mul_nonneg diff.le nn]
    exact ⟨lt.le,iff_of_false lt.ne same⟩
  let f := F z; have pf : 0<f := fpos z zJ
  let s := b/(z*f); let x := fun i => a i/((t i-z)*f)
  have norm : s+∑ i,x i=1 := by
    have v i : x i=(a i/(t i-z))/f := by
      dsimp only [x]; ring_nf; field_simp [(den _ zj i).ne',pf.ne']
    simp_rw [v,←sum_div]; dsimp only [s]; rw [←div_div,←add_div]; exact div_self pf.ne'
  have actual : ok f s x := by
    refine ⟨div_pos pb (mul_pos pz pf),fun i => div_pos (pa _) (mul_pos (den _ zj i) pf),norm,?_⟩
    intro i; dsimp only [s,x]
    field_simp [pb.ne',pf.ne',pz.ne',(den _ zj i).ne',(pa i).ne']; ring_nf; rfl
  refine ⟨z,zJ,eq,fun y hy => ⟨fun e => mono.injOn ⟨hy.1.le,hy.2⟩ ⟨pz.le,zj⟩ (e.trans eq.symm),
    fun e => e ▸ eq⟩,⟨_,_,actual⟩,?_⟩
  intro M s x good; obtain ⟨ps,px,unit,caps⟩ := good
  have pm : 0<M :=
    pos_of_mul_pos_left ((add_pos (div_pos pb ps) (div_pos (pa j) (px j))).trans_le (caps j))
      (pt j).le
  let y := b/(s*M); have py : 0<y := div_pos pb (mul_pos ps pm)
  have yM : y*M=b/s := by dsimp only [y]; field_simp
  have cap i : a i/x i≤M*(t i-y) := by linarith only [caps i,yM]
  have yj : y<t j :=
    sub_pos.mp (pos_of_mul_pos_right ((div_pos (pa j) (px j)).trans_le (cap j)) pm.le)
  have le i : a i/(t i-y)≤M*x i := by
    apply (div_le_iff₀ (den _ yj i)).mpr; linarith only [(div_le_iff₀ (px i)).mp (cap i)]
  have left : b/y=M*s := by dsimp only [y]; field_simp
  have fy : F y≤M := by
    dsimp only [F]; rw [left]; have l := sum_le_sum (s := Finset.univ) (fun i _ => le i)
    rw [←mul_sum] at l; linarith only [l,congrArg (M*·) unit]
  have best := min y ⟨py,yj⟩; refine ⟨best.1.trans fy,⟨?_,?_⟩⟩
  · intro e; have yz := best.2.mp (le_antisymm best.1 (fy.trans_eq e.symm))
    have n : y*(s*M)=b := div_mul_cancel₀ _ (mul_pos ps pm).ne'
    rw [yz] at n left le
    have ss : s=b/(z*M) := (eq_div_iff (mul_pos pz pm).ne').mpr (by linarith only [n])
    refine ⟨ss,fun i => ?_⟩
    have sums : (∑ i,a i/(t i-z))=∑ i,M*x i := by
      rw [←mul_sum]; dsimp only [F] at e; rw [left] at e; linarith only [e,congrArg (M*·) unit]
    have atI := (sum_eq_sum_iff_of_le (fun i _ => le i)).mp sums i (mem_univ i)
    apply (eq_div_iff (mul_pos (den _ zj i) pm).ne').mpr
    linarith only [(div_eq_iff (den _ zj i).ne').mp atI]
  · rintro ⟨hs,hx⟩; have v := unit; simp_rw [hs,hx,←div_div,←sum_div,←add_div] at v
    change F z/M=1 at v; exact ((div_eq_iff pm.ne').mp v).trans (one_mul M)

end MathlibExt.Probability
