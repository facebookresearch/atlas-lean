/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **Four nonzero Walsh terms give a sign table exactly on a signed affine square.**
For distinct labels $A,B,C,D$, all weights nonzero, the four-term expansion takes only
values $1,-1$ exactly when $A\triangle B=C\triangle D$, all magnitudes are $1/2$, and the
product of the weights is negative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.21, p. 37, asks about sign tables with two or three nonzero
coefficients. The complete criterion for a sum of four distinct characters with nonzero weights
to take only sign values is proved here; the four-term classification is not asked or asserted
by that exercise. -/
theorem four_walsh_sign_classification {n : ℕ} (A B C D : Finset (Fin n)) (a b c d : ℝ)
    (distinct : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D)
    (nz : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) :
    let f := fun x => a*cubeChi n A x+b*cubeChi n B x+c*cubeChi n C x+d*cubeChi n D x
    (∀ x,f x=1 ∨ f x= -1) ↔ A ∆ B=C ∆ D ∧ |a|=1/2 ∧ |b|=1/2 ∧ |c|=1/2 ∧ |d|=1/2 ∧ a*b*c*d<0 := by
  classical
  intro f
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct; obtain ⟨za,zb,zc,zd⟩ := nz
  have chi S T x : cubeChi n S x*cubeChi n T x=cubeChi n (S ∆ T) x := by
    have all U : cubeChi n U x=∏ i,if i∈U then cubeVal (x i) else 1 := by simp [cubeChi]
    simp_rw [all]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases l : i∈S <;> by_cases r : i∈T <;> simp [l,r,mem_symmDiff]
  let m := a^2+b^2+c^2+d^2
  have expand x : f x^2=m+2*(a*b)*cubeChi n (A ∆ B) x+2*(a*c)*cubeChi n (A ∆ C) x+
      2*(a*d)*cubeChi n (A ∆ D) x+2*(b*c)*cubeChi n (B ∆ C) x+
      2*(b*d)*cubeChi n (B ∆ D) x+2*(c*d)*cubeChi n (C ∆ D) x := by
    simp_rw [←chi]; dsimp only [f,m]
    linear_combination a^2*(cubeChi_mul_self n A x)+b^2*(cubeChi_mul_self n B x)+
      c^2*(cubeChi_mul_self n C x)+d^2*(cubeChi_mul_self n D x)
  have swap (P Q R T : Finset (Fin n)) (eq : P ∆ Q=R ∆ T) : P ∆ R=Q ∆ T := by
    ext i; have u := Finset.ext_iff.mp eq i; simp only [mem_symmDiff] at u ⊢; tauto
  have side (eq : A ∆ B=C ∆ D) : A ∆ C=B ∆ D ∧ A ∆ D=B ∆ C := by
    exact ⟨swap _ _ _ _ eq,swap _ _ _ _ (eq.trans (symmDiff_comm ..))⟩
  have non {S T : Finset (Fin n)} (ne : S≠T) : S ∆ T≠∅ := fun e => ne (symmDiff_eq_bot.mp e)
  have left (S T U : Finset (Fin n)) (ne : T≠U) : S ∆ T≠S ∆ U := fun e =>
    ne (symmDiff_right_injective S e)
  constructor
  · intro sig; have flat : (fun x => f x^2)=fun _ => (1:ℝ) := by
      funext x; rcases sig x with h|h <;> norm_num [h]
    have eq (S : Finset (Fin n)) := congrArg (fun g => boolFourierCoeff n g S) flat
    simp_rw [funext expand,boolFourierCoeff_add,boolFourierCoeff_const_mul,
      boolFourierCoeff_cubeChi,boolFourierCoeff_const] at eq
    have unit : m=1 := by simpa [non ab,non ac,non ad,non bc,non bd,non cd] using eq ∅
    have plane : A ∆ B=C ∆ D := by
      by_contra ne; have v := eq (A ∆ B)
      rw [symmDiff_comm B C,symmDiff_comm B D] at v
      simp [non ab,bc.symm,bd.symm,ac.symm,ad.symm,Ne.symm ne] at v
      exact v.elim za zb
    obtain ⟨p2,p3⟩ := side plane
    have reduced S : (if S=∅ then m else 0)+2*(a*b+c*d)*(if A ∆ B=S then 1 else 0)+
        2*(a*c+b*d)*(if A ∆ C=S then 1 else 0)+2*(a*d+b*c)*(if A ∆ D=S then 1 else 0)=
        (if S=∅ then 1 else 0) := by
      have z := eq S; rw [←plane,←p2,←p3] at z; linear_combination z
    have u : a*b+c*d=0 := by
      simpa [non ab,left A C B bc.symm,left A D B bd.symm] using reduced (A ∆ B)
    have v2 : a*c+b*d=0 := by
      simpa [non ac,left A B C bc,left A D C cd.symm] using reduced (A ∆ C)
    have w : a*d+b*c=0 := by
      simpa [non ad,left A B D bd,left A C D cd] using reduced (A ∆ D)
    have x : a*(b^2-c^2)=0 := by linear_combination b*u-c*v2
    have y : a*(b^2-d^2)=0 := by linear_combination b*u-d*w
    have bc2 := sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left za)
    have bd2 := sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left za)
    have abcd : a*b= -(c*d) := by linarith only [u]
    have sq := congrArg (fun z : ℝ => z^2) abcd; simp only [mul_pow,neg_sq] at sq
    rw [←bc2,←bd2] at sq; have ab2 := mul_right_cancel₀ (pow_ne_zero 2 zb) sq
    dsimp only [m] at unit; have av : a^2=(1/2:ℝ)^2 := by linarith only [unit,ab2,bc2,bd2]
    have mag {t : ℝ} (e : t^2=(1/2:ℝ)^2) : |t|=1/2 := by
      simpa using (sq_eq_sq_iff_abs_eq_abs ..).mp e
    refine ⟨plane,mag av,mag (ab2.symm.trans av),mag (bc2.symm.trans (ab2.symm.trans av)),
      mag (bd2.symm.trans (ab2.symm.trans av)),?_⟩
    rw [abcd]; nlinarith only [sq_pos_of_ne_zero (mul_ne_zero zc zd)]
  · rintro ⟨plane,p,q,r,s,neg⟩ x; obtain ⟨p2,p3⟩ := side plane
    have v := expand x; rw [←plane,←p2,←p3] at v
    have signs {y : ℝ} (e : |y|=1/2) : y=1/2 ∨ y= -(1/2) := abs_eq (by norm_num) |>.mp e
    have unit : f x^2=1 := by
      dsimp only [m] at v; rcases signs p with l|l <;> rcases signs q with k|k <;>
        rcases signs r with j|j <;> rcases signs s with i|i <;> rw [l,k,j,i] at neg v <;>
        norm_num at neg <;> ring_nf at v <;> exact v
    exact sq_eq_one_iff.mp unit

end BooleanCube
