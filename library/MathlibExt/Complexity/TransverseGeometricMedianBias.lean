/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

private theorem plane_support (a b c d : ℝ) :
    a*c+b*d≤sqrt (a^2+b^2)*sqrt (c^2+d^2) := by
  have u := sq_sqrt (show 0≤a^2+b^2 by positivity)
  have v := sq_sqrt (show 0≤c^2+d^2 by positivity)
  have e : (sqrt (a^2+b^2)*sqrt (c^2+d^2))^2-(a*c+b*d)^2=(a*d-b*c)^2 := by
    rw [mul_pow,u,v]; ring
  nlinarith only [e,sq_nonneg (a*d-b*c),mul_nonneg (sqrt_nonneg (a^2+b^2)) (sqrt_nonneg (c^2+d^2))]

/-- **Saturation of the perpendicular geometric-median displacement of two equal sites.**
Fix $d>0$. Put nominal atoms of total mass $1-e$ at $(\pm d,0)$, equally weighted, and add mass
$0<e<1/2$, $e\ne1/3$, at $(0,b)$. Among all planar locations the unique minimum of expected
Euclidean distance is $(0,s)$, where $s$ is $b$ clipped to the symmetric interval of radius
$d e/\sqrt{1-2e}$. Thus this bound on transverse displacement is attained already with
a finite-height outlier and no larger height moves the median further.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for identities involving absolute and squared
deviations of a sign score. The exact geometric-median displacement under contamination
perpendicular to a two-site cloud is proved here. -/
theorem transverse_geometric_median_bias (d e b : ℝ) (hd : 0 < d)
    (weight : e ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ e ≠ 1 / 3) :
    let N := fun (x y : ℝ) => sqrt (x^2+y^2)
    let F := fun x y => (1-e)/2*(N (x-d) y+N (x+d) y)+e*N x (y-b)
    let c := d*e/sqrt (1-2*e); let s := max (-c) (min b c)
    ∀ x y,(∀ u v,F x y≤F u v) ↔ x=0 ∧ y=s := by
  intro N F c s
  obtain ⟨he,half⟩ := weight.1
  have pd : 0<1-2*e := by linarith
  have pe : 0<1-e := by linarith
  have pc : 0<c := div_pos (mul_pos hd he) (sqrt_pos.mpr pd)
  have rad z : 0<N d z := sqrt_pos.mpr (by positivity)
  have sqN a t : (N a t)^2=a^2+t^2 := sq_sqrt (by positivity)
  have c2 : c^2*(1-2*e)=d^2*e^2 := by
    dsimp only [c]; rw [div_pow,sq_sqrt pd.le,mul_pow,div_mul_cancel₀ _ pd.ne']
  have sl : -c≤s := le_max_left ..
  have su : s≤c := max_le (by linarith) (min_le_right ..)
  have sat : (1-e)*c=e*N d c := by
    apply (sq_eq_sq₀ (mul_pos pe pc).le (mul_pos he (rad c)).le).mp
    rw [mul_pow,mul_pow,sqN]; linear_combination c2
  have bound : |(1-e)*s|≤e*N d s := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos he (rad s)).le).mp
    rw [sq_abs,mul_pow,mul_pow,sqN]
    have v : 0≤c+s := by linarith only [sl]
    nlinarith only [c2,mul_nonneg pd.le (mul_nonneg (sub_nonneg.mpr su) v)]
  have out y : (1-e)*s*(y-s)+e*N d s*(|y-b|-|s-b|)≥0 := by
    by_cases high : c≤b
    · have h : s=c := by
        dsimp only [s]; rw [min_eq_right high,max_eq_right (by linarith : -c≤c)]
      rw [h,sat,abs_of_nonpos (sub_nonpos.mpr high)]
      linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (y-b)) (mul_pos he (rad c)).le]
    by_cases low : b≤ -c
    · have h : s= -c := max_eq_left ((min_le_left _ _).trans low)
      have n : N d (-c)=N d c := by simp [N]
      rw [h,n,abs_of_nonneg (sub_nonneg.mpr low)]
      have f := mul_le_mul_of_nonneg_left (le_abs_self (y-b)) (mul_pos he (rad c)).le
      rw [←sat] at f ⊢; linarith only [f]
    · have h : s=b := by
        dsimp only [s]; rw [min_eq_left (le_of_not_ge high),max_eq_right (le_of_not_ge low)]
      rw [←h,sub_self,abs_zero,sub_zero]
      have v := mul_le_mul_of_nonneg_right bound (abs_nonneg (y-s))
      rw [←abs_mul] at v; linarith only [v,neg_le_abs ((1-e)*s*(y-s))]
  have base : F 0 s=(1-e)*N d s+e*|s-b| := by simp [F,N,Real.sqrt_sq_eq_abs]; ring
  have nom x y : 2*(d^2+s*y)≤N d s*(N (x-d) y+N (x+d) y) := by
    have l := plane_support (-d) s (x-d) y; have r := plane_support d s (x+d) y
    simp only [neg_sq] at l; dsimp only [N]; linarith only [l,r]
  have tail x y : |y-b|≤N x (y-b) := by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp; rw [sq_abs,sqN]
    linarith only [sq_nonneg x]
  have budget x y : (1-e)*(N d s*(N (x-d) y+N (x+d) y)-2*(d^2+s*y))+
      2*e*N d s*(N x (y-b)-|y-b|)≤2*N d s*(F x y-F 0 s) := by
    have norm := sqN d s; rw [base]; dsimp only [F]; have v := congrArg (fun k : ℝ => (1-e)*k) norm
    linarith only [out y,v]
  have best x y : F 0 s≤F x y := by
    have h : 0≤2*N d s*(F x y-F 0 s) := (add_nonneg
      (mul_nonneg pe.le (sub_nonneg.mpr (nom x y)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (tail x y)))).trans (budget x y)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))
  intro x y; constructor
  · intro h; have eq := le_antisymm (h 0 s) (best x y); have bd := budget x y
    rw [eq,sub_self,mul_zero] at bd
    have nz := (mul_eq_zero.mp (show 2*e*N d s*(N x (y-b)-|y-b|)=0 by
      linarith only [bd,mul_nonneg pe.le (sub_nonneg.mpr (nom x y)),
        mul_nonneg (by positivity : 0≤2*e*N d s) (sub_nonneg.mpr (tail x y))])).resolve_left
        (by positivity)
    have z := congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp nz); rw [sqN,sq_abs] at z
    have xx : x=0 := by nlinarith only [z]
    subst x
    have ng : N d s*(N (0-d) y+N (0+d) y)=2*(d^2+s*y) := by
      apply le_antisymm _ (nom 0 y); apply le_of_sub_nonpos; apply nonpos_of_mul_nonpos_right _ pe
      linarith only [bd,mul_nonneg (by positivity : 0≤2*e*N d s) (sub_nonneg.mpr (tail 0 y))]
    have ss : N d s*N d y=d^2+s*y := by simpa [N] using (show N d s*N d y=d^2+s*y from by
      dsimp only [N] at ng ⊢; simp only [zero_sub,zero_add,neg_sq] at ng; linarith only [ng])
    have v := congrArg (fun t : ℝ => t^2) ss; rw [mul_pow,sqN,sqN] at v
    have zero : (d*(y-s))^2=0 := by linear_combination v
    exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp zero)).resolve_left hd.ne')⟩
  · rintro ⟨rfl,rfl⟩; exact best

end MathlibExt.Probability
