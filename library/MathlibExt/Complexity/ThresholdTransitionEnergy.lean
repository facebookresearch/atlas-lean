/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set MeasureTheory intervalIntegral

/-- **Least squared-slope energy of a threshold transition of prescribed rise.**
A transition on $[0,D]$ starts and ends with zero slope. Its slope is continuous and
$M$-Lipschitz there. Fix $0<a<D/2$ and prescribe the rise $Ma(D-a)$. Without any
pointwise cap or sign restriction on a competing slope, the unique energy minimizer
is $M\min(a,x,D-x)$. Its integrated squared slope is $M^2a^2(D-4a/3)$.
Every other feasible slope pays at least its squared $L^2$ distance from this minimizer
in excess energy. Uniqueness is on the transition interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.41, pp. 380–381, asks for controlled approximations to a
threshold. The minimum squared-slope energy under a prescribed rise and Lipschitz slope bound is
proved here. -/
theorem threshold_transition_energy (D M a : ℝ) (m : 0 < M) (pos : 0 < a) (h : 2 * a < D) :
    let T := fun x : ℝ => M*min a (min x (D-x))
    let fit := fun v : ℝ → ℝ => Continuous v ∧ v 0=0 ∧ v D=0 ∧
      (∀ x∈Icc 0 D,∀ y∈Icc 0 D,|v x-v y|≤M*|x-y|) ∧ (∫ x in 0..D,v x)=M*a*(D-a)
    let E := fun v : ℝ → ℝ => ∫ x in 0..D,(v x)^2
    fit T ∧ E T=M^2*a^2*(D-4*a/3) ∧ ∀ v,fit v →
      (∫ x in 0..D,(v x-T x)^2)≤E v-E T ∧ (E v=E T ↔ EqOn v T (Icc 0 D)) := by
  intro T fit E
  have d : 0<D := by linarith
  have mid : a≤D-a := by linarith
  have tail : D-a≤D := by linarith
  have co : Continuous T := by dsimp only [T]; fun_prop
  have left x (hx : x∈Icc 0 a) : T x=M*x := by
    dsimp only [T]; rw [min_eq_left (by linarith only [hx.2,h] : x≤D-x),min_eq_right hx.2]
  have right x (hx : x∈Icc (D-a) D) : T x=M*(D-x) := by
    dsimp only [T]; rw [min_eq_right (by linarith only [hx.1,h] : D-x≤x),
      min_eq_right (by linarith only [hx.1] : D-x≤a)]
  have flat x (hx : x∈Icc a (D-a)) : T x=M*a := by
    dsimp only [T]; rw [min_eq_left (le_min hx.1 (by linarith only [hx.2]))]
  have split (f : ℝ → ℝ) (cf : Continuous f) : (∫ x in 0..D,f (T x))=
      (∫ x in 0..a,f (M*x))+(∫ _ in a..D-a,f (M*a))+(∫ x in D-a..D,f (M*(D-x))) := by
    have ic i j : IntervalIntegrable (fun x => f (T x)) volume i j :=
      (cf.comp co).intervalIntegrable (μ := volume) i j
    rw [←integral_add_adjacent_intervals (ic 0 a) (ic a D),
      ←integral_add_adjacent_intervals (ic a (D-a)) (ic (D-a) D),add_assoc]
    congr 1
    · apply integral_congr; rw [uIcc_of_le pos.le]; exact fun x hx => congrArg f (left x hx)
    · congr 1
      · apply integral_congr; rw [uIcc_of_le mid]; exact fun x hx => congrArg f (flat x hx)
      · apply integral_congr; rw [uIcc_of_le tail]; exact fun x hx => congrArg f (right x hx)
  have mirror (f : ℝ → ℝ) : (∫ x in D-a..D,f (D-x))=∫ x in 0..a,f x := by
    rw [integral_comp_sub_left]; simp
  have area : (∫ x in 0..D,T x)=M*a*(D-a) := by
    have e := split id continuous_id; dsimp only [id] at e
    rw [e,mirror (fun x => M*x),intervalIntegral.integral_const_mul M (fun x => x),
      integral_id,intervalIntegral.integral_const,smul_eq_mul]; ring
  have cost : E T=M^2*a^2*(D-4*a/3) := by
    have e := split (fun x : ℝ => x^2) (continuous_id.pow 2)
    dsimp only [E]; rw [e,mirror (fun x => (M*x)^2)]
    simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul (M^2) (fun x : ℝ => x^2),
      integral_pow,intervalIntegral.integral_const,smul_eq_mul]; norm_num; ring
  have ok : fit T := by
    refine ⟨co,by simp [T,d.le,pos.le],by simp [T,d.le,pos.le],?_,area⟩
    intro x _ y _; dsimp only [T]; rw [←mul_sub,abs_mul,abs_of_pos m]
    apply mul_le_mul_of_nonneg_left _ m.le; apply (abs_min_sub_min_le_max a _ a _).trans
    apply max_le; · simp
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [show D-x-(D-y)= -(x-y) by ring,abs_neg,max_self]
  refine ⟨ok,cost,?_⟩; intro v hv; obtain ⟨cv,z,e,lip,fixed⟩ := hv
  let cross := fun x => (T x-M*a)*(v x-T x)
  have nn x (hx : x∈Icc 0 D) : 0≤cross x := by
    dsimp only [cross]; by_cases le : x≤a
    · rw [left x ⟨hx.1,le⟩]; apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left le m.le)
      · have u := lip x hx 0 ⟨le_rfl,d.le⟩; rw [z,sub_zero,sub_zero,abs_of_nonneg hx.1] at u
        exact sub_nonpos.mpr ((le_abs_self _).trans u)
    · by_cases ge : D-a≤x
      · rw [right x ⟨ge,hx.2⟩]; apply mul_nonneg_of_nonpos_of_nonpos
        · exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by linarith) m.le)
        · have u := lip x hx D ⟨d.le,le_rfl⟩
          rw [e,sub_zero,abs_of_nonpos (sub_nonpos.mpr hx.2)] at u
          exact sub_nonpos.mpr ((le_abs_self _).trans (u.trans_eq (by ring)))
      · rw [flat x ⟨le_of_not_ge le,le_of_not_ge ge⟩,sub_self,zero_mul]
  let gap := fun x => (v x-T x)^2
  have id x : (v x)^2 = gap x+(T x)^2+2*cross x+2*(M*a)*(v x-T x) := by
    dsimp only [gap,cross]; ring
  have clean : (∫ x in 0..D,v x-T x)=0 := by
    rw [intervalIntegral.integral_sub (cv.intervalIntegrable ..) (co.intervalIntegrable ..),
      fixed,area,sub_self]
  have cc : Continuous cross := (co.sub continuous_const).mul (cv.sub co)
  have cg : Continuous gap := (cv.sub co).pow 2
  have ci (f : ℝ → ℝ) (c : Continuous f) := c.intervalIntegrable (μ := volume) 0 D
  have ident : E v=(∫ x in 0..D,gap x)+E T+2*(∫ x in 0..D,cross x) := by
    dsimp only [E]; conv_lhs => enter [1,x]; rw [id]
    have quad := ci (fun x => (T x)^2) (co.pow 2)
    have twice := ci (fun x => 2*cross x) (continuous_const.mul cc)
    have correction := ci (fun x => 2*(M*a)*(v x-T x)) (continuous_const.mul (cv.sub co))
    have g := ci gap cg
    rw [intervalIntegral.integral_add (f := fun x => gap x+T x^2+2*cross x)
        (g := fun x => 2*(M*a)*(v x-T x)) ((g.add quad).add twice) correction,
      intervalIntegral.integral_add (f := fun x => gap x+T x^2) (g := fun x => 2*cross x)
        (g.add quad) twice,intervalIntegral.integral_add (f := gap) (g := fun x => T x^2) g quad,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,clean,
      mul_zero,add_zero]
  have price : (∫ x in 0..D,gap x)≤E v-E T := by
    linarith only [ident,intervalIntegral.integral_nonneg (μ := volume) d.le nn]
  refine ⟨price,⟨?_,?_⟩⟩
  · intro eq x hx; by_contra ne
    have gt := intervalIntegral.integral_pos d cg.continuousOn (fun t _ => sq_nonneg (v t-T t))
      ⟨x,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
    linarith only [price,eq,gt]
  · intro eq; apply integral_congr; rw [uIcc_of_le d.le]; exact fun x hx => congrArg (·^2) (eq hx)

end MathlibExt.Probability
