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
open Finset Set
open scoped BigOperators

/-- Symmetric relative absolute error for positive readings and reports. -/
noncomputable def relativeGap (x y : ℝ) : ℝ := |x-y|/(x+y)

private theorem gapBridge (a z b y : ℝ) (pa : 0 < a) (az : a < z) (zb : z < b) (py : 0 < y)
    (outside : y ≤ a ∨ b ≤ y) :
    let t := (z-a)*(b+z)/((b-a)*(2*z))
    (1-t)*relativeGap a y+t*relativeGap b y<relativeGap z y := by
  intro t; have pz := pa.trans az; have pb := pz.trans zb
  have eq : relativeGap z y-((1-t)*relativeGap a y+t*relativeGap b y)=
      y*(z-a)*(b-z)*|z-y|/(z*(a+y)*(b+y)*(z+y)) := by
    dsimp only [relativeGap,t]; rcases outside with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans az.le)),
        abs_of_nonneg (sub_nonneg.mpr (h.trans (az.trans zb).le))]
      field_simp [(sub_pos.mpr (az.trans zb)).ne']; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (zb.le.trans h)),
        abs_of_nonpos (sub_nonpos.mpr ((az.trans zb).le.trans h))]
      field_simp [(sub_pos.mpr (az.trans zb)).ne']; ring
  apply sub_pos.mp; rw [eq]
  have ne : z-y≠0 := sub_ne_zero.mpr (by rcases outside with h|h <;> linarith)
  exact div_pos (mul_pos (mul_pos (mul_pos py (sub_pos.mpr az)) (sub_pos.mpr zb)) (abs_pos.mpr ne))
    (by positivity)

private theorem relativeSite {I : Type*} [Fintype I] [Nonempty I] (w x : I → ℝ)
    (pw : ∀ i, 0 < w i) (px : ∀ i, 0 < x i) (z : ℝ) (pz : 0 < z) (miss : ∀ i, z ≠ x i) :
    ∃ i,(∑ j,w j*relativeGap (x i) (x j))<(∑ j,w j*relativeGap z (x j)) := by
  classical
  let lo := univ.filter fun i => x i<z; let hi := univ.filter fun i => z<x i
  by_cases below : lo.Nonempty
  · obtain ⟨i,ii,imax⟩ := exists_max_image lo x below; have iz := (mem_filter.mp ii).2
    by_cases above : hi.Nonempty
    · obtain ⟨k,kk,kmin⟩ := exists_min_image hi x above; have zk := (mem_filter.mp kk).2
      let t := (z-x i)*(x k+z)/((x k-x i)*(2*z))
      have pos : 0<t := div_pos (mul_pos (sub_pos.mpr iz) (add_pos (px k) pz))
        (mul_pos (sub_pos.mpr (iz.trans zk)) (by positivity))
      have small : t<1 := (div_lt_one (mul_pos (sub_pos.mpr (iz.trans zk)) (by positivity))).mpr
        (by nlinarith only [mul_pos (sub_pos.mpr zk) (add_pos pz (px i))])
      have localGap j : (1-t)*relativeGap (x i) (x j)+t*relativeGap (x k) (x j)
          < relativeGap z (x j) := by
        apply gapBridge _ _ _ _ (px i) iz zk (px j); rcases lt_or_gt_of_ne (miss j) with l|g
        · right; exact kmin j (mem_filter.mpr ⟨mem_univ _,l⟩)
        · left; exact imax j (mem_filter.mpr ⟨mem_univ _,g⟩)
      have eq j : w j*((1-t)*relativeGap (x i) (x j)+t*relativeGap (x k) (x j))=
          (1-t)*(w j*relativeGap (x i) (x j))+t*(w j*relativeGap (x k) (x j)) := by ring
      have e := sum_lt_sum_of_nonempty univ_nonempty
        (fun j _ => mul_lt_mul_of_pos_left (localGap j) (pw j))
      simp_rw [eq,sum_add_distrib,←mul_sum] at e; by_contra! all
      linarith only [e,mul_le_mul_of_nonneg_left (all i) (sub_nonneg.mpr small.le),
        mul_le_mul_of_nonneg_left (all k) pos.le]
    · refine ⟨i,sum_lt_sum_of_nonempty univ_nonempty (fun j _ => mul_lt_mul_of_pos_left ?_ (pw j))⟩
      have lt : x j<z := lt_of_not_ge (by
        intro h; exact above ⟨j,mem_filter.mpr ⟨mem_univ _,h.lt_of_ne (miss j)⟩⟩)
      have le := imax j (mem_filter.mpr ⟨mem_univ _,lt⟩); dsimp only [relativeGap]
      rw [abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg (sub_nonneg.mpr lt.le)]
      apply (div_lt_div_iff₀ (add_pos (px i) (px j)) (add_pos pz (px j))).mpr
      nlinarith only [mul_pos (px j) (sub_pos.mpr iz)]
  · obtain ⟨k,_,min⟩ := exists_min_image univ x univ_nonempty
    have zk : z<x k := lt_of_not_ge (by
      intro h; exact below ⟨k,mem_filter.mpr ⟨mem_univ _,h.lt_of_ne (miss k).symm⟩⟩)
    refine ⟨k,sum_lt_sum_of_nonempty univ_nonempty (fun j _ => mul_lt_mul_of_pos_left ?_ (pw j))⟩
    have le := min j (mem_univ j); dsimp only [relativeGap]
    rw [abs_of_nonpos (sub_nonpos.mpr le),abs_of_nonpos (sub_nonpos.mpr (zk.le.trans le))]
    apply (div_lt_div_iff₀ (add_pos (px k) (px j)) (add_pos pz (px j))).mpr
    nlinarith only [mul_pos (px j) (sub_pos.mpr zk)]

/-- **Relative-error medians lie on the data, with an exact threshold for a new outer atom.**
For a positive finite score law use loss $|x-y|/(x+y)$ for positive reports. All global
minimizers are observed sites of minimum risk. If a new atom $h$ lies above the data,
a contamination weight strictly between zero and one makes $h$ optimal exactly when it
reaches every site threshold
$G_i/(G_i+L(x_i,h))$, where $G_i$ is the positive part of the nominal risk difference
$R(h)-R(x_i)$. Equality of risks is allowed at the boundary weight.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about absolute deviations of a sign-valued
reading. Localization and a remote-atom contamination price for symmetric relative absolute
error is proved here. -/
theorem relative_error_median_break {I : Type*} [Fintype I] [Nonempty I] (p x : I → ℝ)
    (pp : ∀ i, 0 < p i) (px : ∀ i, 0 < x i) (h : ℝ) (out : ∀ i, x i < h) :
    let R := fun z => ∑ i,p i*relativeGap z (x i)
    let G := fun i => max (R h-R (x i)) 0
    let C := fun e z => (1-e)*R z+e*relativeGap z h
    (∀ z>0,(∀ y>0,R z≤R y) ↔ ∃ i,z=x i ∧ ∀ j,R z≤R (x j)) ∧ ∀ e∈Set.Ioo (0:ℝ) 1,
      (∀ y>0,C e h≤C e y) ↔ ∀ i,G i/(G i+relativeGap (x i) h)≤e := by
  classical
  intro R G C
  have dom z (pz : 0<z) : ∃ i,R (x i)≤R z := by
    by_cases hit : ∃ i,z=x i
    · obtain ⟨i,rfl⟩ := hit; exact ⟨i,le_rfl⟩
    · obtain ⟨i,v⟩ := relativeSite p x pp px z pz (fun i eq => hit ⟨i,eq⟩); exact ⟨i,v.le⟩
  refine ⟨fun z pz => ⟨fun opt => ?_,fun ⟨_,_,v⟩ y py => ?_⟩,fun e pe => ?_⟩
  · have hit : ∃ i,z=x i := by
      by_contra! miss; obtain ⟨i,lt⟩ := relativeSite p x pp px z pz miss
      exact lt.not_ge (opt _ (px i))
    obtain ⟨i,eq⟩ := hit; exact ⟨i,eq,fun j => opt _ (px j)⟩
  · obtain ⟨i,b⟩ := dom y py; exact (v i).trans b
  · let w : Option I → ℝ := fun i => i.elim e (fun j => (1-e)*p j)
    let Y : Option I → ℝ := fun i => i.elim h x
    have ph := (px (Classical.arbitrary I)).trans (out _)
    have pw i : 0<w i  := by
      cases i <;> first | exact pe.1 | exact mul_pos (sub_pos.mpr pe.2) (pp _)
    have py i : 0<Y i  := by
      cases i <;> first | exact ph | exact px _
    have val z : (∑ i,w i*relativeGap z (Y i))=C e z := by
      rw [Fintype.sum_option]; dsimp [w,Y,C,R]; simp_rw [mul_assoc,←mul_sum]; ring
    have cond i : C e h≤C e (x i) ↔ G i/(G i+relativeGap (x i) h)≤e := by
      have pos : 0<relativeGap (x i) h :=
        div_pos (abs_pos.mpr (sub_ne_zero.mpr (out i).ne)) (add_pos (px i) ph)
      rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (le_max_right _ _) pos)]; dsimp only [C,G]
      rw [show relativeGap h h=0 by simp [relativeGap]]; by_cases a : 0≤R h-R (x i)
      · rw [max_eq_left a]; constructor <;> intro b <;> linarith only [b]
      · rw [max_eq_right (le_of_not_ge a)]; constructor <;> intro _ <;>
          linarith only [mul_pos pe.1 pos,
            mul_pos (sub_pos.mpr pe.2) (show 0<R (x i)-R h by linarith)]
    constructor
    · exact fun v i => (cond i).mp (v _ (px i))
    · intro v z pz; by_cases hit : ∃ i,Y i=z
      · obtain ⟨i,rfl⟩ := hit; cases i <;> first | exact le_rfl | exact (cond _).mpr (v _)
      · obtain ⟨i,b⟩ := relativeSite w Y pw py z pz (fun i e => hit ⟨i,e.symm⟩)
        rw [val,val] at b; apply le_trans _ b.le
        cases i <;> first | exact le_rfl | exact (cond _).mpr (v _)

end MathlibExt.Probability
