/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Four moments identify an asymmetric two-location mixture with common Gaussian noise.**
A two-point signal has ordered locations $a,a+d$ with $d>0$ and upper-site mass
$p\in(0,1)$ distinct from one half. Add centered independent Gaussian noise of variance
$v$. Let $C,K$ be the third and fourth cumulants and $H$ the between-site variance.
The only positive solution of $2H^3+KH=C^2$ is $p(1-p)d^2$. Then $C/H$ gives the
signed displacement imbalance, and its square plus $4H$ is $d^2$. Thus the four
marginal moments separate the weight, both sites and the noise variance without a
second observation channel. The computations use Gaussian conditional moments.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks for a fourth-moment dispersion identity for a
degree-one sign-cube score. The nonsymmetric two-location inverse under common Gaussian noise is
proved here. -/
theorem skew_location_cumulant_inverse (a d p v : ℝ) (pd : 0 < d) (pp : p ∈ Ioo (0 : ℝ) 1)
    (asym : p ≠ 1 / 2) :
    let M := fun a d p : ℝ => a+p*d
    let W := fun d p v : ℝ => v+p*(1-p)*d^2
    let C := fun d p v : ℝ => (1-p)*((-p*d)^3+3*(-p*d)*v)+p*(((1-p)*d)^3+3*(1-p)*d*v)
    let K := fun d p v : ℝ => (1-p)*((-p*d)^4+6*(-p*d)^2*v+3*v^2)+
      p*(((1-p)*d)^4+6*((1-p)*d)^2*v+3*v^2)-3*(W d p v)^2
    let H := p*(1-p)*d^2; let c := C d p v; let k := K d p v
    c≠0 ∧ (∀ h>0,2*h^3+k*h=c^2 ↔ h=H) ∧ sqrt (4*H+(c/H)^2)=d ∧
      ∀ A D P V,0<D → P∈Ioo (0:ℝ) 1 →
        ((M A D P=M a d p ∧ W D P V=W d p v ∧ C D P V=c ∧ K D P V=k) ↔
          A=a ∧ D=d ∧ P=p ∧ V=v) := by
  intro M W C K H c k
  let B := fun x z : ℝ => z*(1-z)*x^2
  let U := fun x z : ℝ => (1-2*z)*x
  have cform x z y : C x z y=B x z*U x z := by dsimp only [C,B,U]; ring
  have kform x z y : K x z y=B x z*((U x z)^2-2*B x z) := by dsimp only [K,W,B,U]; ring
  have scale x z : 4*B x z+(U x z)^2=x^2 := by dsimp only [B,U]; ring
  have poly x z y : 2*(B x z)^3+K x z y*B x z=(C x z y)^2 := by rw [cform,kform]; ring
  have pos x z (px : 0<x) (pz : z∈Ioo (0:ℝ) 1) : 0<B x z := mul_pos
    (mul_pos pz.1 (sub_pos.mpr pz.2)) (sq_pos_of_pos px)
  have hH : 0<H := pos _ _ pd pp
  have nz : c≠0 := by
    rw [show c=B d p*U d p from cform ..]; exact mul_ne_zero hH.ne' (mul_ne_zero (by
      intro z; apply asym; linarith only [z]) pd.ne')
  have eq : 2*H^3+k*H=c^2 := poly ..
  have uniq h (ph : 0<h) : 2*h^3+k*h=c^2 ↔ h=H := by
    refine ⟨fun sol => ?_,fun z => z ▸ eq⟩
    have fact : (h-H)*(2*h^2*H+2*h*H^2+c^2)=0 := by linear_combination H*sol-h*eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by positivity))
  have disp : c/H=U d p := (div_eq_iff hH.ne').mpr (by rw [show c=H*U d p from cform ..,mul_comm])
  have root : sqrt (4*H+(c/H)^2)=d := by
    rw [disp,show 4*H+(U d p)^2=d^2 from scale ..,sqrt_sq pd.le]
  refine ⟨nz,uniq,root,fun A D P V pD pP => ⟨?_,?_⟩⟩
  · rintro ⟨mm,ww,cc,kk⟩; have z := poly D P V; rw [cc,kk] at z
    have same := (uniq _ (pos _ _ pD pP)).mp z
    have u : U D P=U d p := by
      apply mul_left_cancel₀ hH.ne'
      calc H*U D P=B D P*U D P := by rw [same]
           _=c := (cform D P V).symm.trans cc
           _=H*U d p := cform d p v
    have s := scale D P; rw [same,u] at s; have dx : D=d := by nlinarith only [s,scale d p,pd,pD]
    have px : P=p := by
      rw [dx] at u; dsimp only [U] at u; have z := mul_right_cancel₀ pd.ne' u; linarith only [z]
    subst D; subst P; exact ⟨by dsimp only [M] at mm; linarith only [mm],rfl,rfl,by
      dsimp only [W] at ww; linarith only [ww]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩

end MathlibExt.Probability
