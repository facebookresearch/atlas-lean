/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private lemma pinnedPair {a b x y : ℝ} (pa : 0 < a) (pb : 0 < b) (px : 0 ≤ x) (py : 0 ≤ y)
    (h : a * x + b * y ≤ 0) : x=0 ∧ y=0 := by
  have m := mul_nonneg pa.le px; have n := mul_nonneg pb.le py
  constructor
  · exact (mul_eq_zero.mp (le_antisymm (by linarith only [h,n]) m)).resolve_left pa.ne'
  · exact (mul_eq_zero.mp (le_antisymm (by linarith only [h,m]) n)).resolve_left pb.ne'

/-- **Positive approximation error for simulating a binary experiment.**
Two hidden states give source success probabilities $0<p<r<1$ and target probabilities
$0\le x\le y\le1$. After seeing a failure or success, output success with probability
$u$ or $v$, respectively. Measure error by the larger of the two rowwise total variations.
If the larger normalized boundary violation $e$ displayed below is positive, the least
error is $e$. The uniquely optimal randomization produces row probabilities $x+e,y-e$;
the two rows therefore suffer equal, opposite signed errors. Both input and output
channels here have one binary observation, not a sequence of repeated observations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about finite-law total variation. The
sharp positive simulation error and optimal randomized postprocessing for binary observations
are proved here. -/
theorem binary_approximation_defect (p r x y : ℝ) (pp : 0 < p) (pr : p < r) (rr : r < 1)
    (xx : 0 ≤ x) (xy : x ≤ y) (yy : y ≤ 1) :
    let D := r-p
    let L := (p*y-r*x)/(p+r)
    let U := ((1-p)*y-(1-r)*x-D)/(2-p-r)
    let e := max L U
    let m := fun z a b : ℝ => (1-z)*a+z*b
    let loss := fun a b => max |m p a b-x| |m r a b-y|
    let X := x+e; let Y := y-e
    let a := (r*X-p*Y)/D; let b := ((1-p)*Y-(1-r)*X)/D
    0<e → a∈Icc (0:ℝ) 1 ∧ b∈Icc (0:ℝ) 1 ∧ m p a b=X ∧ m r a b=Y ∧ loss a b=e ∧
      ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,e≤loss u v ∧ (loss u v=e ↔ u=a ∧ v=b) := by
  intro D L U e m loss X Y a b pos
  have pd : 0<D := sub_pos.mpr pr; have rp := pp.trans pr
  have den := add_pos pp rp; have dens : 0<2-p-r := by linarith only [pr,rr]
  have ll : L*(p+r)=p*y-r*x := div_mul_cancel₀ _ den.ne'
  have uu : U*(2-p-r)=(1-p)*y-(1-r)*x-D := div_mul_cancel₀ _ dens.ne'
  have small : e≤(y-x)/2 := by
    apply max_le
    · apply (div_le_iff₀ den).mpr; nlinarith only [mul_nonneg pd.le (add_nonneg xx (xx.trans xy))]
    · apply (div_le_iff₀ dens).mpr; dsimp only [D] at *
      nlinarith only [mul_nonneg (sub_nonneg.mpr pr.le) (show 0≤2-x-y by linarith only [xy,yy])]
  have z1 : a*D=r*X-p*Y := div_mul_cancel₀ _ pd.ne'
  have z2 : b*D=(1-p)*Y-(1-r)*X := div_mul_cancel₀ _ pd.ne'
  have aa : 0≤a := by
    apply div_nonneg _ pd.le; dsimp only [X,Y,e]
    nlinarith only [ll,mul_le_mul_of_nonneg_right (le_max_left L U) den.le]
  have bb : b≤1 := by
    apply (div_le_iff₀ pd).mpr; dsimp only [X,Y,e]
    nlinarith only [uu,mul_le_mul_of_nonneg_right (le_max_right L U) dens.le]
  have ab : a≤b := by
    apply (div_le_div_iff_of_pos_right pd).mpr; dsimp only [X,Y]; linarith only [small]
  have px : m p a b=X := by dsimp only [m,a,b,D]; field_simp [sub_ne_zero.mpr pr.ne']; ring
  have ry : m r a b=Y := by dsimp only [m,a,b,D]; field_simp [sub_ne_zero.mpr pr.ne']; ring
  have value : loss a b=e := by dsimp only [loss]; rw [px,ry]; simp [X,Y,abs_of_pos pos]
  refine ⟨⟨aa,ab.trans bb⟩,⟨aa.trans ab,bb⟩,px,ry,value,?_⟩
  intro u hu v hv
  have first : r*m p u v-p*m r u v=D*u := by dsimp only [m,D]; ring
  have second : (1-p)*m r u v-(1-r)*m p u v=D*v := by dsimp only [m,D]; ring
  have exactFit (le : loss u v≤e) : u=a ∧ v=b := by
    have hi := ((abs_le.mp ((le_max_left ..).trans le)).2 : m p u v-x≤e)
    have lo := ((abs_le.mp ((le_max_right ..).trans le)).1 : -e≤m r u v-y)
    have hX : 0≤X-m p u v := by dsimp only [X]; linarith
    have hY : 0≤m r u v-Y := by dsimp only [Y]; linarith
    have pins : X-m p u v=0 ∧ m r u v-Y=0 := by
      rcases le_total U L with h|h
      · apply pinnedPair rp pp hX hY; dsimp only [X,Y,e]; rw [max_eq_left h]
        nlinarith only [ll,first,mul_nonneg pd.le hu.1]
      · apply pinnedPair (sub_pos.mpr rr) (sub_pos.mpr (pr.trans rr)) hX hY
        dsimp only [X,Y,e]; rw [max_eq_right h]
        nlinarith only [uu,second,mul_le_mul_of_nonneg_left hv.2 pd.le]
    rw [←sub_eq_zero.mp pins.1,sub_eq_zero.mp pins.2] at first second
    constructor <;> apply mul_right_cancel₀ pd.ne' <;> linarith only [first,second,z1,z2]
  by_cases le : loss u v≤e
  · obtain ⟨rfl,rfl⟩ := exactFit le; simp [value]
  · exact ⟨le_of_not_ge le,⟨fun h => (le h.le).elim,fun ⟨h,k⟩ => by rwa [h,k]⟩⟩

end MathlibExt.Probability
