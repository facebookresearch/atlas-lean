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
open Real

/-- **Two baseline reader means, their two changes and two covariances calibrate
two binary tests.**
A latent positive class has different interior prevalences in two cohorts. Each binary
reader has the same two response probabilities in both cohorts and is more likely to report
a positive on a true positive. The readers are conditionally independent given class.
Order the cohorts by prevalence. Divide the lower-cohort covariance by the product of the
two marginal increases to get $f$. Let $t$ be one plus the covariance change divided by
that product. The prevalence gap is $d=1/\sqrt{t^2+4f}$ and the lower prevalence is
$(1-td)/2$. All four reader probabilities then follow using the baseline means, without
choosing among quadratic roots.
The normalized covariances and inferred probability bounds give a feasibility test.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.35, p. 181, considers two conditionally independent binary
reports of a fair bit. Proved here: the oriented two-cohort inverse for unequal reader errors.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_cohort_reader_covariance_inverse (x y dx dy c e : ℝ) (xp : 0 < dx)
    (yp : 0 < dy) (cp : 0 < c) :
    let f := c/(dx*dy); let t := 1+(e-c)/(dx*dy); let d := 1/sqrt (t^2+4*f)
    let u := (1-t*d)/2; let v := u+d; let g := dx/d; let h := dy/d
    let a := x-g*u; let b := y-h*u
    let ok := fun a b g h u v : ℝ => 0≤a ∧ 0≤b ∧ 0<g ∧ 0<h ∧ a+g≤1 ∧ b+h≤1 ∧ 0<u ∧ u<v ∧ v<1
    let fit := fun a b g h u v : ℝ => a+g*u=x ∧ b+h*u=y ∧ g*(v-u)=dx ∧ h*(v-u)=dy ∧
      g*h*u*(1-u)=c ∧ g*h*v*(1-v)=e
    fit a b g h u v ∧ ∀ A B G H U V,ok A B G H U V ∧ fit A B G H U V ↔
      ok a b g h u v ∧ A=a ∧ B=b ∧ G=g ∧ H=h ∧ U=u ∧ V=v := by
  intro f t d u v g h a b ok fit
  have pos := mul_pos xp yp; have fp : 0<f := div_pos cp pos
  have rad : 0<t^2+4*f := by positivity
  have root := sq_sqrt rad.le; have dp : 0<d := one_div_pos.mpr (sqrt_pos.mpr rad)
  have scale : d^2*(t^2+4*f)=1 := by
    dsimp only [d]; field_simp [(sqrt_pos.mpr rad).ne']; linarith only [root]
  have uc : u*(1-u)=d^2*f := by dsimp only [u]; nlinarith only [scale]
  have df : v*(1-v)-u*(1-u)=d^2*(t-1) := by dsimp only [v,u]; ring
  have gh : g*h*d^2=dx*dy := by dsimp only [g,h]; field_simp
  have low : g*h*u*(1-u)=c := by rw [mul_assoc (g*h),uc,←mul_assoc,gh]; dsimp only [f]; field_simp
  have high : g*h*v*(1-v)=e := by
    have z := congrArg (fun z : ℝ => g*h*z) df
    have shift : (dx*dy)*(t-1)=e-c := by dsimp only [t]; field_simp; ring
    nlinarith only [low,z,shift,congrArg (fun z : ℝ => z*(t-1)) gh]
  have direct : fit a b g h u v := by
    dsimp only [fit,a,b,v,g,h]; refine ⟨by ring,by ring,?_,?_,low,high⟩ <;> field_simp <;> ring
  refine ⟨direct,?_⟩; intro A B G H U V; constructor
  · rintro ⟨leg,ex⟩; obtain ⟨x₀,y₀,dx₀,dy₀,c₀,e₀⟩ := ex
    have gap := sub_pos.mpr leg.2.2.2.2.2.2.2.1
    have muls : dx*dy=G*H*(V-U)^2 := by rw [←dx₀,←dy₀]; ring
    have gp := leg.2.2.1; have hp := leg.2.2.2.1
    have ff : f=U*(1-U)/(V-U)^2 := by dsimp only [f]; rw [muls,←c₀]; field_simp
    have tt : t=(1-2*U)/(V-U) := by dsimp only [t]; rw [muls,←c₀,←e₀]; field_simp; ring
    have dom : t^2+4*f=(1/(V-U))^2 := by rw [ff,tt]; field_simp; ring
    have ds : d=V-U := by dsimp only [d]; rw [dom,sqrt_sq (one_div_pos.mpr gap).le]; simp
    have uu : u=U := by dsimp only [u]; rw [tt,ds]; field_simp; ring
    have vv : v=V := by dsimp only [v]; rw [uu,ds]; ring
    have gg : g=G := (div_eq_iff dp.ne').mpr (by rw [ds]; exact dx₀.symm)
    have hh : h=H := (div_eq_iff dp.ne').mpr (by rw [ds]; exact dy₀.symm)
    have aa : a=A := by dsimp only [a]; rw [gg,uu]; linarith only [x₀]
    have bb : b=B := by dsimp only [b]; rw [hh,uu]; linarith only [y₀]
    exact ⟨by rw [uu,vv,gg,hh,aa,bb]; exact leg,aa.symm,bb.symm,gg.symm,hh.symm,uu.symm,vv.symm⟩
  · rintro ⟨leg,rfl,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨leg,direct⟩

end InformationTheory
