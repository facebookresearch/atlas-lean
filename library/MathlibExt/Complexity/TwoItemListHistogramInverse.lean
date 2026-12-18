/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial

/-- **Four list-count histograms identify the baseline law jointly with two binary items.**
Four survey arms record the same baseline count, augmented by neither of two binary items,
by each alone, or by both. Encode their finite histograms as polynomials $P,Q,R,S$.
The four latent pattern histograms, retaining their dependence on baseline count, are
unique. Feasibility requires normalization of $P$, exact divisibility of the two first
differences by $X-1$ and of the mixed difference by $(X-1)^2$, and nonnegative coefficients
in the four resulting cells. Neither the items nor the baseline need be independent.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, asks about interpolating a cube table under
independent input choices. Inversion of the four corners of a two-item inclusion design for
possibly dependent responses and baseline count is proved here. -/
theorem two_item_list_histogram_inverse (P Q R S : ℝ[X]) :
    let d : ℝ[X] := X-1
    let A := (Q-P) /ₘ d; let B := (R-P) /ₘ d; let C := (S-Q-R+P) /ₘ (d^2)
    let nn := fun (p : ℝ[X]) => ∀ i,0≤p.coeff i
    let fit := fun (u v w z : ℝ[X]) => nn u ∧ nn v ∧ nn w ∧ nn z ∧ P.eval 1=1 ∧
      u+v+w+z=P ∧ u+X*v+w+X*z=Q ∧ u+v+X*w+X*z=R ∧ u+X*v+X*w+X^2*z=S
    (∀ u v w z, fit u v w z ↔
      P.eval 1=1 ∧ d∣Q-P ∧ d∣R-P ∧ d^2∣S-Q-R+P ∧
      nn (P-A-B+C) ∧ nn (A-C) ∧ nn (B-C) ∧ nn C ∧
      u=P-A-B+C ∧ v=A-C ∧ w=B-C ∧ z=C) := by
  intro d A B C nn fit u v w z
  have mon : d.Monic := by simpa only [C_1] using (monic_X_sub_C (1:ℝ))
  have md : d≠0 := mon.ne_zero; have mon2 := mon.pow 2
  have exactDiv (t f : ℝ[X]) (h : f.Monic) (div : f∣t) : t /ₘ f * f=t := by
    have e := modByMonic_add_div t f; rw [(modByMonic_eq_zero_iff_dvd h).mpr div,zero_add] at e
    simpa [mul_comm] using e
  constructor
  · rintro ⟨nu,nv,nw,nz,unit,p,q,r,s⟩
    have a : Q-P=(v+z)*d := by dsimp only [d]; rw [←p,←q]; ring
    have b : R-P=(w+z)*d := by dsimp only [d]; rw [←p,←r]; ring
    have c : S-Q-R+P=z*d^2 := by dsimp only [d]; rw [←p,←q,←r,←s]; ring
    have da : d∣Q-P := ⟨_,a.trans (mul_comm ..)⟩
    have db : d∣R-P := ⟨_,b.trans (mul_comm ..)⟩
    have dc : d^2∣S-Q-R+P := ⟨_,c.trans (mul_comm ..)⟩
    have ea : A=v+z := mul_right_cancel₀ md ((exactDiv _ _ mon da).trans a)
    have eb : B=w+z := mul_right_cancel₀ md ((exactDiv _ _ mon db).trans b)
    have ec : C=z := mul_right_cancel₀ (pow_ne_zero 2 md) ((exactDiv _ _ mon2 dc).trans c)
    have ev : A-C=v := by rw [ea,ec]; ring
    have ew : B-C=w := by rw [eb,ec]; ring
    have eu : P-A-B+C=u := by rw [←p,ea,eb,ec]; ring
    rw [ev,ew,eu,ec]; exact ⟨unit,da,db,dc,nu,nv,nw,nz,rfl,rfl,rfl,rfl⟩
  · rintro ⟨unit,da,db,dc,nu,nv,nw,nz,rfl,rfl,rfl,rfl⟩
    have e : A*d=Q-P := exactDiv _ _ mon da; have f : B*d=R-P := exactDiv _ _ mon db
    have g : C*d^2=S-Q-R+P := exactDiv _ _ mon2 dc
    dsimp only [d] at e f g
    refine ⟨nu,nv,nw,nz,unit,by ring,?_,?_,?_⟩
    · linear_combination e
    · linear_combination f
    · linear_combination e+f+g

end MathlibExt.Probability
