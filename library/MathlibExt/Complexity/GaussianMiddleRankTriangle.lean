/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **The three Gaussian middle-rank shares fill exactly an open triangle.**
Three independent Gaussian readings have the same mean and positive variances.
Only the identity of the middle reading is retained. Its share is the angle between
the two Gaussian difference vectors divided by $\pi$. All three shares must be below
one half, and this is the only restriction besides positivity and normalization. They
determine the original variances up to common scale, with reversed strict ordering.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Sheppard’s formula on p. 120 relates Gaussian sign agreement to
correlation. The inverse and feasible triangle for three middle ranks are proved here. -/
theorem gaussian_middle_rank_triangle (u v w : ℝ) :
    let D := fun a b c : ℝ => sqrt (a*b+b*c+c*a)
    let M := fun a b c : ℝ => (π/2-arctan (a/D a b c))/π
    let T := fun p : ℝ => tan (π/2-π*p)
    let fit := fun a b c : ℝ => 0<a ∧ 0<b ∧ 0<c ∧ M a b c=u ∧ M b c a=v ∧ M c a b=w
    ((∃ a b c,fit a b c) ↔ (u∈Ioo (0:ℝ) (1/2) ∧ v∈Ioo (0:ℝ) (1/2) ∧ w∈Ioo (0:ℝ) (1/2)) ∧
      u+v+w=1) ∧ ∀ a b c,fit a b c → (T u,T v,T w)=(a/D a b c,b/D a b c,c/D a b c) := by
  intro D M T fit
  have rot a b c : D b c a=D a b c := by dsimp only [D]; congr 1; ring
  have data a b c (pa : 0<a) (pb : 0<b) (pc : 0<c) :
      let d := D a b c; let x := a/d; let y := b/d; let z := c/d
      0<x ∧ 0<y ∧ 0<z ∧ x*y+y*z+z*x=1 := by
    intro d x y z; have hp : 0<a*b+b*c+c*a := by positivity
    have pd : 0<d := sqrt_pos.mpr hp; have sq : d^2=a*b+b*c+c*a := sq_sqrt hp.le
    refine ⟨div_pos pa pd,div_pos pb pd,div_pos pc pd,?_⟩
    dsimp only [x,y,z]; field_simp [pd.ne']; linear_combination -sq
  have angle x (px : 0<x) : (π/2-arctan x)/π∈Ioo (0:ℝ) (1/2) := by
    refine ⟨div_pos (sub_pos.mpr (arctan_lt_pi_div_two _)) pi_pos,(div_lt_iff₀ pi_pos).mpr ?_⟩
    linarith only [arctan_pos.mpr px]
  have inv x : T ((π/2-arctan x)/π)=x := by
    dsimp only [T]; rw [show π/2-π*((π/2-arctan x)/π)=arctan x by field_simp; ring,tan_arctan]
  have sides p (h : p∈Ioo (0:ℝ) (1/2)) : 0<π/2-π*p ∧ π/2-π*p<π/2 := by
    constructor <;> nlinarith only [mul_pos pi_pos h.1,mul_pos pi_pos (sub_pos.mpr h.2)]
  constructor
  · constructor
    · rintro ⟨a,b,c,pa,pb,pc,rfl,rfl,rfl⟩; obtain ⟨px,py,pz,sq⟩ := data a b c pa pb pc
      let d := D a b c; let x := a/d; let y := b/d; let z := c/d
      dsimp only [M]; rw [rot a b c,rot b c a,rot a b c]
      refine ⟨⟨angle _ px,angle _ py,angle _ pz⟩,?_⟩
      change x*y+y*z+z*x=1 at sq
      have less : x*y<1 := by nlinarith only [sq,mul_pos py pz,mul_pos pz px]
      have eq : (x+y)/(1-x*y)=z⁻¹ := by
        rw [←one_div]; apply (div_eq_div_iff (sub_pos.mpr less).ne' (show z≠0 from pz.ne')).mpr
        linear_combination sq
      have sum : arctan x+arctan y+arctan z=π/2 := by
        rw [arctan_add less,eq,arctan_inv_of_pos pz]; ring
      change (π/2-arctan x)/π+(π/2-arctan y)/π+(π/2-arctan z)/π=1
      field_simp [pi_ne_zero]; linarith only [sum]
    · rintro ⟨⟨pu,pv,pw⟩,unit⟩
      let a := π/2-π*u; let b := π/2-π*v; let c := π/2-π*w
      have sa : 0<a ∧ a<π/2 := sides u pu; have sb : 0<b ∧ b<π/2 := sides v pv
      have sc : 0<c ∧ c<π/2 := sides w pw
      have ca := cos_pos_of_mem_Ioo
        (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [sa.1,pi_pos],sa.2⟩)
      have cb := cos_pos_of_mem_Ioo
        (show b∈Ioo (-(π/2)) (π/2) from ⟨by linarith [sb.1,pi_pos],sb.2⟩)
      have cc := cos_pos_of_mem_Ioo
        (show c∈Ioo (-(π/2)) (π/2) from ⟨by linarith [sc.1,pi_pos],sc.2⟩)
      have eq : a+b+c=π/2 := by dsimp only [a,b,c]; linear_combination -π*unit
      have zero := congrArg cos eq; rw [cos_add,cos_add,sin_add,cos_pi_div_two] at zero
      have det : tan a*tan b+tan b*tan c+tan c*tan a=1 := by
        simp only [tan_eq_sin_div_cos]; field_simp [ca.ne',cb.ne',cc.ne']; linear_combination -zero
      have one : D (tan a) (tan b) (tan c)=1 := by dsimp only [D]; rw [det,sqrt_one]
      have back p (h : p∈Ioo (0:ℝ) (1/2)) : (π/2-arctan (T p))/π=p := by
        dsimp only [T]; have e := sides p h
        rw [arctan_tan (by linarith only [e.1,pi_pos]) e.2]; field_simp; ring
      refine ⟨tan a,tan b,tan c,tan_pos_of_pos_of_lt_pi_div_two sa.1 sa.2,
        tan_pos_of_pos_of_lt_pi_div_two sb.1 sb.2,tan_pos_of_pos_of_lt_pi_div_two sc.1 sc.2,?_⟩
      dsimp only [M]; rw [rot (tan b) (tan c) (tan a),rot (tan a) (tan b) (tan c),one]
      simp only [div_one]; exact ⟨back u pu,back v pv,back w pw⟩
  · rintro a b c ⟨_,_,_,rfl,rfl,rfl⟩; dsimp only [M]; rw [inv,inv,inv,rot b c a,rot a b c]

end MathlibExt.Probability
