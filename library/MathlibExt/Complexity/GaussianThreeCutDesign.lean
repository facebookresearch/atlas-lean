/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open ProbabilityTheory MeasureTheory Set Real

/-- **D-optimal three-cut design for joint Gaussian location and scale.**
At location zero and scale one, use a fresh independent Gaussian draw per binary observation,
with nonnegative real design weights summing to one at $-t,0,t$ for fixed $t>0$. Maximize
the determinant of the weighted mean of the single-cut information matrices.
Let $w(x)=\phi(x)^2/(\Phi(x)(1-\Phi(x)))$. A local displacement of
location by $uh$ and of scale by $vh$ gives information $w(x)(u+xv)^2$ at cut $x$.
Put $H=w(t)$ and $C=w(0)$. The determinant-maximizing design splits its outer mass
evenly. That total mass is one for $C\le2H$, and $C/(2(C-H))$ otherwise. The optimum
is unique, including at the boundary $C=2H$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, defines the standard Gaussian density and
distribution function. The joint location-scale design on three fixed threshold readings is
proved here. -/
theorem gaussian_three_cut_design (t : ℝ) (pt : 0 < t) :
    let F := fun x => cdf (gaussianReal 0 1) x
    let f := gaussianPDFReal 0 1
    let w := fun x => (f x)^2/(F x*(1-F x))
    let C := w 0; let H := w t
    let E := fun a b => (a*w (-t)+(1-a-b)*C+b*H)*((a*w (-t)+b*H)*t^2)-
      ((b*H-a*w (-t))*t)^2
    let g := if C≤2*H then 1 else C/(2*(C-H))
    (∀ x u v : ℝ,(deriv (fun h => F ((x-u*h)/(1+v*h))) 0)^2/(F x*(1-F x))=w x*(u+x*v)^2) ∧
      0<g ∧ g≤1 ∧ ∀ a b : ℝ,0≤a → 0≤b → a+b≤1 →
        E a b≤E (g/2) (g/2) ∧ (E a b=E (g/2) (g/2) ↔ a=g/2 ∧ b=g/2) := by
  intro F f w C H E g
  have mon : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  have pos x : 0<F x := (cdf_nonneg _ (x-1)).trans_lt (mon (by linarith : x-1<x))
  have unit x : F x<1 := by
    have l := pos (-x); dsimp only [F] at l ⊢; rw [cdf_gaussianReal_neg] at l; linarith
  have pw x : 0<w x := div_pos (sq_pos_of_pos (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (mul_pos (pos x) (sub_pos.mpr (unit x)))
  have even : w (-t)=H := by
    have sym : f (-t)=f t := by simp [f,gaussianPDFReal]
    dsimp only [w,H]; rw [sym,show F (-t)=1-F t from cdf_gaussianReal_neg t]; ring
  have der (x u v : ℝ) : HasDerivAt (fun h => (x-u*h)/(1+v*h)) (-u-x*v) 0 := by
    convert ((hasDerivAt_const 0 x).sub ((hasDerivAt_id 0).const_mul u)).div
      (((hasDerivAt_id 0).const_mul v).const_add 1) (by simp) using 1 <;> first | rfl | simp
  refine ⟨?_,?_⟩
  · intro x u v
    have h := (hasDerivAt_stdNormal_cdf ((x-u*0)/(1+v*0))).comp 0 (der x u v)
    change HasDerivAt (fun h => F ((x-u*h)/(1+v*h))) _ 0 at h
    rw [h.deriv]; dsimp only [w,f]; simp; ring
  let K := fun m : ℝ => C*m+(H-C)*m^2
  have form a b : E a b=t^2*H*(K (a+b)-H*(b-a)^2) := by dsimp only [E,K]; rw [even]; ring
  have opt : 0<g ∧ g≤1 ∧ ∀ m∈Icc (0:ℝ) 1,K m≤K g ∧ (K m=K g ↔ m=g) := by
    dsimp only [g]; split_ifs with h
    · refine ⟨zero_lt_one,le_rfl,?_⟩; intro m hm
      by_cases eq : m=1
      · simp [eq]
      · have x : 0<1-m := sub_pos.mpr (hm.2.lt_of_ne eq)
        have pos : 0<H+(H-C)*m := by
          have a := mul_pos (pw t) x; have b := mul_nonneg (sub_nonneg.mpr h) hm.1
          nlinarith only [a,b]
        have lt : K m<K 1 := by dsimp only [K]; nlinarith only [mul_pos x pos]
        exact ⟨lt.le,iff_of_false lt.ne eq⟩
    · have hc := pw 0; have ph := pw t; change 0<C at hc; change 0<H at ph
      have den : 0<2*(C-H) := by linarith
      let z := C/(2*(C-H)); have eq : z*(2*(C-H))=C := div_mul_cancel₀ _ den.ne'
      refine ⟨div_pos hc den,(div_le_one den).mpr (by linarith),?_⟩; intro m _
      have id : K z-K m=(C-H)*(m-z)^2 := by dsimp only [K]; linear_combination (m-z)*eq
      have coeff : 0<C-H := by linarith
      have le := sub_nonneg.mp (show 0≤K z-K m by rw [id]; positivity)
      refine ⟨le,⟨fun e => ?_,fun e => e ▸ rfl⟩⟩; change K m=K z at e
      rw [e,sub_self] at id; exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
        ((mul_eq_zero.mp id.symm).resolve_left coeff.ne'))
  refine ⟨opt.1,opt.2.1,?_⟩; intro a b pa pb budget
  obtain ⟨best,unique⟩ := opt.2.2 (a+b) ⟨add_nonneg pa pb,budget⟩
  rw [form,form,show g/2+g/2=g by ring,sub_self]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
  have posH : 0<H := pw t; have scale := mul_pos (sq_pos_of_pos pt) posH
  have loss := mul_nonneg posH.le (sq_nonneg (b-a))
  refine ⟨mul_le_mul_of_nonneg_left (by linarith only [loss,best]) scale.le,⟨?_,?_⟩⟩
  · intro e; have eq := mul_left_cancel₀ scale.ne' e
    have m := unique.mp (le_antisymm best (by linarith only [eq,loss]))
    have ba : b=a := by
      by_contra h; have z := mul_pos posH (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      linarith only [eq,best,z]
    constructor <;> linarith only [m,ba]
  · rintro ⟨rfl,rfl⟩; rw [show g/2+g/2=g by ring,sub_self]; ring

end MathlibExt.Probability
