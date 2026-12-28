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
open scoped BigOperators

/-- **Deleting a cube input inflates its Walsh-band residual by the inverse missing leverage.**
For a proper frequency band $B$, fit by least squares on every vertex except $z$. The
unique fitted table is the full-data projection plus a multiple of the projected point
indicator. Its prediction error at $z$ is the full-data residual divided by
$1-|B|/2^n$, including for an empty band.

Source: T. Hastie, R. Tibshirani and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
Exercise 7.3(a), equation (7.64), p. 258: for a least-squares projection, the residual at a
deleted point is the full-data residual divided by `1 - S_ii`. Here the projection is onto the
Walsh band `B`, and the divisor is `1 - |B|/2^n`. For context: R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Exercise 3.41(a), p. 90, asks about estimating low-degree Fourier coefficients from one sample
batch; it does not state this result. -/
theorem walsh_deleted_site_regression {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n)
    (B : Finset (Finset (Fin n))) (proper : B ≠ univ) :
    let band := fun h : BoolCube n → ℝ => ∀ S,S∉B → boolFourierCoeff n h S=0
    let P := fun (h : BoolCube n → ℝ) x => ∑ S∈B,boolFourierCoeff n h S*cubeChi n S x
    let N := (2:ℝ)^n
    let d := fun x : BoolCube n => if x=z then (1:ℝ) else 0
    let b := (P f z-f z)/(1-(B.card:ℝ)/N)
    let g := P (fun x => f x+b*d x)
    let loss := fun h : BoolCube n → ℝ => ∑ x∈univ.erase z,(h x-f x)^2
    band g ∧ (∀ x,g x=P f x+b*P d x) ∧ g z-f z=b ∧
      ∀ h,band h → loss h=loss g+(∑ x∈univ.erase z,(h x-g x)^2) ∧ (loss h=loss g ↔ h=g) := by
  classical
  intro band P N d b g loss
  have np : 0<N := by dsimp [N]; positivity
  have cf u S : boolFourierCoeff n (P u) S=if S∈B then boolFourierCoeff n u S else 0 := by
    have e x : P u x=∑ T,(if T∈B then boolFourierCoeff n u T else 0)*cubeChi n T x := by
      simp [P,ite_mul]
    rw [funext e,boolFourierCoeff_sum_mul_cubeChi]
  have imp S : boolFourierCoeff n d S=cubeChi n S z/N := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]; simp [d,ite_mul,N]
  have pd : P d z=(B.card:ℝ)/N := by
    dsimp only [P]; simp_rw [imp,div_mul_eq_mul_div,cubeChi_mul_self,←sum_div]; simp
  have lev : 0<1-(B.card:ℝ)/N := sub_pos.mpr ((div_lt_one np).mpr (by
    dsimp only [N]
    exact_mod_cast (by simpa using (card_lt_iff_ne_univ B).mpr proper : B.card<2^n)))
  have line x : g x=P f x+b*P d x := by
    dsimp only [g,P]
    simp_rw [boolFourierCoeff_add,boolFourierCoeff_const_mul,add_mul,
      mul_assoc,sum_add_distrib,←mul_sum]
  have site : g z-f z=b := by
    rw [line,pd]; have e := (div_mul_cancel₀ (P f z-f z) lev.ne')
    change b*(1-_) = _ at e; linarith only [e]
  let y := fun x => f x+b*d x
  have yz : y z=g z := by dsimp [y,d]; simp; linarith only [site]
  have bg : band g := fun S h => by change boolFourierCoeff n (P y) S=0; simp [cf,h]
  refine ⟨bg,line,site,?_⟩; intro h bh
  have orth : (𝔼 x,(h x-g x)*(g x-y x))=0 := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]; apply sum_eq_zero; intro S _
    simp_rw [boolFourierCoeff_sub]
    change (_-boolFourierCoeff n (P y) S)*(boolFourierCoeff n (P y) S-_)=0
    by_cases e : S∈B <;> simp [cf,e,bh S]
  have removed : (∑ x∈univ.erase z,(h x-g x)*(g x-f x))=0 := by
    rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at orth
    have all := orth.resolve_right (by positivity)
    rw [←sum_erase_add _ _ (mem_univ z),yz,sub_self,mul_zero,add_zero] at all
    refine Eq.trans (sum_congr rfl (fun x hx => ?_)) all; simp [y,d,ne_of_mem_erase hx]
  have gap : loss h=loss g+(∑ x∈univ.erase z,(h x-g x)^2) := by
    have e x : (h x-f x)^2=(g x-f x)^2+(h x-g x)^2+2*((h x-g x)*(g x-f x)) := by ring
    dsimp only [loss]; simp_rw [e,sum_add_distrib,←mul_sum,removed]; ring
  refine ⟨gap,⟨?_,fun eq => by rw [eq]⟩⟩; intro eq
  have sums : (∑ x∈univ.erase z,(h x-g x)^2)=0 := by linarith only [gap,eq]
  have same x (ne : x≠z) : h x=g x := by
    have v := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sums x
      (mem_erase.mpr ⟨ne,mem_univ _⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp v)
  obtain ⟨S,miss⟩ : ∃ S,S∉B := by by_contra! all; exact proper (eq_univ_of_forall all)
  have diff : (fun x => h x-g x)=fun x => (h z-g z)*d x := by
    funext x; by_cases e : x=z <;> simp [d,e,same x]
  have zero := congrArg (fun u => boolFourierCoeff n u S) diff
  simp only [boolFourierCoeff_sub,boolFourierCoeff_const_mul,bh S miss,bg S miss,imp,
    sub_zero] at zero
  have nz : cubeChi n S z/N≠0 := div_ne_zero (by
    rcases cubeChi_eq_one_or_neg_one S z with e|e <;> norm_num [e]) np.ne'
  have atz := sub_eq_zero.mp ((mul_eq_zero.mp zero.symm).resolve_right nz)
  funext x; by_cases e : x=z <;> simp [e,atz,same x]

end BooleanCube
