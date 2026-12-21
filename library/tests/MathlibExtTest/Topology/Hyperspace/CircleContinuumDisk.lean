/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.CircleContinuumDisk
import MathlibExt.Topology.TDA.PersistenceModule
import Mathlib.Tactic

open Metric Set Function TopologicalSpace CircleContinuum

namespace CircleArcTest

local notation "T" => UnitAddCircle
local notation "R" => Icc (0 : ℝ) (1/2)

private lemma d (a b : ℝ) (h : |a-b| ≤ 1/2) : dist (a : T) (b : T) = |a-b| := by
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub]; apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
  simpa using h

-- No-wrap regime: the formula coincides with the actual interval theorem in the TDA library.
example (a b : ℝ) (r s : R) (h : |a-b| + max (r : ℝ) s ≤ 1/2) :
    hausdorffDist (closedBall (a : T) (r : ℝ)) (closedBall (b : T) (s : ℝ)) =
      hausdorffDist (Icc (a-r) (a+r)) (Icc (b-s) (b+s)) := by
  have ha : a-r ≤ a+r := by linarith [r.prop.1]
  have hb : b-s ≤ b+s := by linarith [s.prop.1]
  rw [arc_distance, d a b (by linarith [le_max_left (r : ℝ) s,r.prop.1])]
  conv_rhs => rw [hausdorffDist,MathlibExt.Topology.TDA.hausdorffEDist_Icc_Icc ha hb,
    ENNReal.toReal_ofReal (le_max_of_le_left (abs_nonneg _))]
  simp only [abs_eq_max_neg] at h ⊢; grind

-- Large arcs: center distance 1/2, Hausdorff distance only 1/8.
example : hausdorffDist (closedBall (0 : T) (3/8)) (closedBall (((1/2 : ℝ) : T)) (3/8)) = 1/8 := by
  let r : R := ⟨3/8,by norm_num,by norm_num⟩
  have hd : dist (0 : T) (((1/2 : ℝ) : T)) = 1/2 := by simpa using d 0 (1/2) (by norm_num)
  have hh := arc_distance 0 ((1/2 : ℝ) : T) r r; rw [hd] at hh; norm_num [r] at hh ⊢; exact hh

-- Two different semicircles have the same two endpoints. Both quarters are at radius
-- 1/4 from both centers; the Hausdorff separation of the closed arcs is positive.
example : let c : T := 0; let d' : T := ((1/2 : ℝ) : T)
    let p : T := ((1/4 : ℝ) : T); let q : T := ((-(1/4) : ℝ) : T)
    p ≠ q ∧ dist p c = 1/4 ∧ dist q c = 1/4 ∧ dist p d' = 1/4 ∧ dist q d' = 1/4 ∧
      hausdorffDist (closedBall c (1/4)) (closedBall d' (1/4)) = 1/4 := by
  dsimp only
  have eq : ((-(1/4) : ℝ) : T) = ((3/4 : ℝ) : T) := by
    rw [show (3/4 : ℝ) = -(1/4)+1 by ring,QuotientAddGroup.mk_add]; simp
  have h (a b : ℝ) (hh : |a-b| ≤ 1/2) := d a b hh
  have hc : dist (0 : T) ((1/2 : ℝ) : T) = 1/2 := by simpa using h 0 (1/2) (by norm_num)
  refine ⟨fun e ↦ ?_,?_,?_,?_,?_,?_⟩
  · have hh := h (1/4) (-(1/4)) (by norm_num); rw [e,dist_self] at hh; norm_num at hh
  · simpa using h (1/4) 0 (by norm_num)
  · simpa using h (-(1/4)) 0 (by norm_num)
  · norm_num [h (1/4) (1/2) (by norm_num)]
  · rw [eq,h (3/4) (1/2) (by norm_num)]; norm_num
  · let r : R := ⟨1/4,by norm_num,by norm_num⟩
    have hh := arc_distance 0 ((1/2 : ℝ) : T) r r; rw [hc] at hh; norm_num [r] at hh ⊢; exact hh

-- With centers 0 and a half-turn, the two radius-1/4 arcs cover the circle and
-- meet exactly at the two quarters. Their unordered endpoint sets cannot distinguish them.
example : let c : T := 0; let h : T := ((1/2 : ℝ) : T)
    closedBall c (1/4) ∪ closedBall h (1/4) = univ ∧
    closedBall c (1/4) ∩ closedBall h (1/4) = {((1/4 : ℝ) : T), ((-(1/4) : ℝ) : T)} := by
  dsimp only
  have rep (x : T) : ∃ t : ℝ, (t : T) = x ∧ dist x 0 = |t| ∧
      dist x ((1/2 : ℝ) : T) = 1/2 - |t| := by
    let v := AddCircle.equivIco 1 (-(1/2)) x; let t := v.val
    have ht : |t| ≤ 1/2 := abs_le.mpr ⟨v.prop.1,by linarith [v.prop.2]⟩
    have hx : (t : T) = x := AddCircle.coe_equivIco
    refine ⟨t,hx,?_,?_⟩
    · rw [← hx]; simpa using d t 0 (by simpa using ht)
    · rw [← hx]; rcases le_total 0 t with pos | neg
      · rw [d t (1/2) (by rw [abs_le] at ht ⊢; constructor <;> linarith),
          abs_of_nonneg pos,abs_of_nonpos (by linarith [(abs_le.mp ht).2])]; ring
      · have hh : ((1/2 : ℝ) : T) = ((-(1/2) : ℝ) : T) := by
          conv_lhs => rw [show (1/2 : ℝ) = -(1/2)+1 by ring,QuotientAddGroup.mk_add]
          simp
        rw [hh,d t (-(1/2)) (by rw [abs_le] at ht ⊢; constructor <;> linarith),
          abs_of_nonpos neg,abs_of_nonneg (by linarith [(abs_le.mp ht).1])]; ring
  constructor
  · apply eq_univ_of_forall; intro x; obtain ⟨t,_,h₁,h₂⟩ := rep x
    change dist x 0 ≤ 1/4 ∨ dist x _ ≤ 1/4; rw [h₁,h₂]; grind
  · ext x; change (dist x 0 ≤ 1/4 ∧ dist x _ ≤ 1/4) ↔ _; constructor
    · obtain ⟨t,hx,h₁,h₂⟩ := rep x; rw [h₁,h₂]; rintro ⟨le,ge⟩
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht] at le ge; left; exact hx.symm.trans (congrArg _ (by linarith : t = 1/4))
      · rw [abs_of_nonpos ht] at le ge; right; exact hx.symm.trans (congrArg _ (by linarith : t = -(1/4)))
    · rintro (rfl | rfl)
      · have hh := d (1/4) (1/2) (by norm_num); have h₁ := d (1/4) 0 (by norm_num)
        norm_num at hh h₁; exact ⟨by simpa using h₁.le,hh.le⟩
      · have e : ((-(1/4) : ℝ) : T) = ((3/4 : ℝ) : T) := by
          rw [show (3/4 : ℝ) = -(1/4)+1 by ring,QuotientAddGroup.mk_add]; simp
        have hh := d (3/4) (1/2) (by norm_num); have h₁ := d (-(1/4)) 0 (by norm_num)
        norm_num at hh h₁; exact ⟨by simpa using h₁.le,by rw [e]; exact hh.le⟩

-- The indicated disk coordinates really take singletons to the boundary and the full
-- circle to zero, independently of the direction chosen at the collapsed end.
example : ∃ e : {K : NonemptyCompacts T // IsConnected (K : Set T)} ≃ₜ closedBall (0 : ℂ) 1,
    ∀ c : T, (e (arc c ⟨0,by norm_num,by norm_num⟩)).val = c.toCircle ∧
      (e (arc c ⟨1/2,by norm_num,le_rfl⟩)).val = 0 := by
  obtain ⟨e,h⟩ := disk_model; exact ⟨e,fun c ↦ ⟨by rw [h]; norm_num,by rw [h]; norm_num⟩⟩

end CircleArcTest
