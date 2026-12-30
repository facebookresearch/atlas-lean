/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Filter
open scoped Topology

/-- **Exact geometric error for alternating binary table scaling.**
Start with four positive entries $a,b,c,d$ in row order. Multiply the first column
by a positive factor, normalize the two rows to equal masses, then rescale the columns
to equal masses; repeat. The column multiplier ratio before row normalization tends
to $s=\sqrt{bd/(ac)}$. For any starting ratio $x>0$, the error coordinate
$(x-s)/(x+s)$ is multiplied at each round by the squared relative contrast of
$\sqrt{ad}$ and $\sqrt{bc}$. The resulting ratio is unique, and one round suffices
from all starts precisely when the original table has determinant zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite probability spaces. The
alternating-scaling formula for a positive binary table is proved here. -/
theorem binary_scaling_exact_rate (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (pd : 0 < d) :
    let F := fun x => x*(b/(a*x+b)+d/(c*x+d))/(a*x/(a*x+b)+c*x/(c*x+d))
    let s := sqrt (b*d/(a*c))
    let h := sqrt (a*d); let l := sqrt (b*c)
    let k := ((h-l)/(h+l))^2
    let e := fun x => (x-s)/(x+s)
    (∀ x,0<x → ∀ n,0<F^[n] x ∧ e (F^[n] x)=k^n*e x ∧
      F^[n] x=s*(1+k^n*e x)/(1-k^n*e x)) ∧
      (∀ x,0<x → Tendsto (fun n => F^[n] x) atTop (𝓝 s)) ∧
      (∀ x,0<x → (F x=x ↔ x=s)) ∧ ((∀ x,0<x → F x=s) ↔ a*d=b*c) := by
  intro F s h l k e
  have ps : 0<s := sqrt_pos.mpr (div_pos (mul_pos pb pd) (mul_pos pa pc))
  have ss : a*c*s^2=b*d := by rw [sq_sqrt (div_pos (mul_pos pb pd) (mul_pos pa pc)).le]; field_simp
  have ph : 0<h := sqrt_pos.mpr (mul_pos pa pd); have pl : 0<l := sqrt_pos.mpr (mul_pos pb pc)
  have hh : h^2=a*d := sq_sqrt (mul_pos pa pd).le
  have ll : l^2=b*c := sq_sqrt (mul_pos pb pc).le
  have cross : a*c*s=h*l := by
    have sq : (a*c*s)^2=(h*l)^2 := by rw [mul_pow h l,hh,ll]; linear_combination a*c*ss
    exact (sq_eq_sq₀ (mul_pos (mul_pos pa pc) ps).le (mul_pos ph pl).le).mp sq
  have kn : 0≤k := sq_nonneg _
  have ku : k<1 := by
    dsimp only [k]; rw [div_pow]; apply (div_lt_one (sq_pos_of_pos (add_pos ph pl))).mpr
    nlinarith only [mul_pos ph pl]
  have frac x (px : 0<x) : F x=((a*d+b*c)*x+2*b*d)/(2*a*c*x+a*d+b*c) := by
    dsimp only [F]; field_simp; ring
  have forward x (px : 0<x) : 0<F x := by rw [frac x px]; positivity
  have step x (px : 0<x) : e (F x)=k*e x := by
    have den : 0<2*a*c*x+a*d+b*c := by positivity
    have plus : (F x+s)*(2*a*c*x+a*d+b*c)=(h+l)^2*(x+s) := by
      rw [add_mul,frac _ px,div_mul_cancel₀ _ den.ne']
      linear_combination -(x+s)*hh -(x+s)*ll -2*ss +2*x*cross +2*s*cross
    have minus : (F x-s)*(2*a*c*x+a*d+b*c)=(h-l)^2*(x-s) := by
      rw [sub_mul,frac _ px,div_mul_cancel₀ _ den.ne'];
      linear_combination -(x-s)*hh -(x-s)*ll -2*ss -2*x*cross +2*s*cross
    dsimp only [e,k]; rw [div_pow,div_mul_div_comm]
    apply (div_eq_div_iff (add_pos (forward _ px) ps).ne' (mul_pos (sq_pos_of_pos (add_pos ph pl))
      (add_pos px ps)).ne').mpr
    apply mul_right_cancel₀ den.ne'; linear_combination ((h+l)^2*(x+s))*minus - ((h-l)^2*(x-s))*plus
  have rec' x (px : 0<x) n : 0<F^[n] x ∧ e (F^[n] x)=k^n*e x := by
    induction n with
    | zero => simpa using px
    | succ n ih =>
      rw [Function.iterate_succ_apply',step _ ih.1,ih.2,pow_succ']
      exact ⟨forward _ ih.1,by ring⟩
  have inv x (px : 0<x) : x=s*(1+e x)/(1-e x) := by
    have dn : e x<1 := (div_lt_one (add_pos px ps)).mpr (by linarith)
    apply (eq_div_iff (sub_pos.mpr dn).ne').mpr; have f := div_mul_cancel₀ (x-s) (add_pos px ps).ne'
    change e x*(x+s)=x-s at f; linarith only [f]
  have all x (px : 0<x) n : F^[n] x=s*(1+k^n*e x)/(1-k^n*e x) := by
    have y := inv _ (rec' x px n).1; rwa [(rec' x px n).2] at y
  refine ⟨fun x px n => ⟨(rec' x px n).1,(rec' x px n).2,all x px n⟩,?_,?_,?_⟩
  · intro x px; have z := (tendsto_pow_atTop_nhds_zero_of_lt_one kn ku).mul_const (e x)
    simp only [zero_mul] at z; simp_rw [all x px]
    simpa [Pi.div_def] using (((tendsto_const_nhds (x := s)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add z)).div ((tendsto_const_nhds (x := (1:ℝ))).sub z) (by
        norm_num : (1:ℝ)-0≠0))
  · intro x px; constructor
    · intro fixed; have h := step x px; rw [fixed] at h
      have z : (1-k)*e x=0 := by linarith only [h]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr
        ku).ne')).resolve_right (add_pos px ps).ne')
    · rintro rfl
      have z : e s=0 := by simp [e]
      simpa [z] using all s ps 1
  · constructor
    · intro each; have z := step (2*s) (by positivity); rw [each _ (by positivity)] at z
      have tgt : e s=0 := by simp [e]
      rw [tgt] at z
      have epos : 0<e (2*s) := div_pos (by linarith) (by positivity)
      have zk := (mul_eq_zero.mp z.symm).resolve_right epos.ne'
      have eq := sub_eq_zero.mp ((div_eq_zero_iff.mp ((pow_eq_zero_iff (by decide)).mp
        zk)).resolve_right (add_pos ph pl).ne')
      linarith only [hh,ll,congrArg (·^2) eq]
    · intro eq x px; have same : h=l := by dsimp only [h,l]; rw [eq]
      have z : k=0 := by simp [k,same]
      simpa [z] using all x px 1

end MathlibExt.Probability
