/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MappingTorus

open Topology MappingTorus Set Function unitInterval

noncomputable section

-- The genuine endpoint condition suffices for unique continuous descent, including for a
-- noncompact or non-Hausdorff fibre. No agreement on the rest of the cylinder is assumed.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ X) (F : C(I × X, Y))
    (seam : ∀ x, F (0, x) = F (1, h x)) :
    ∃! g : C(MappingTorus h, Y), g.comp (cylinderMap h) = F := by
  obtain ⟨q, eqs⟩ := cylinder_presentation h
  have hf : FactorsThrough F (cylinderMap h) := by
    rintro ⟨s, x⟩ ⟨t, y⟩ he
    rcases (eqs _ _).mp he with e | ⟨ht, hs, hx⟩ | ⟨hs, ht, hy⟩
    · exact congrArg F e
    · change t = 0 at ht
      change s = 1 at hs
      change x = h y at hx
      subst t; subst s; subst x
      exact (seam y).symm
    · change s = 0 at hs
      change t = 1 at ht
      change y = h x at hy
      subst s; subst t; subst y
      exact seam x
  refine ⟨q.lift F hf, q.lift_comp F hf, fun g hg ↦ ?_⟩
  ext z
  obtain ⟨u, rfl⟩ := q.surjective z
  exact ContinuousMap.congr_fun (hg.trans (q.lift_comp F hf).symm) u

-- Two charts over time zero, using lifts zero and one, agree after exactly one application of h.
example {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) (x : X) :
    let u : Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := ⟨0, by constructor <;> norm_num⟩
    let v : Ioo ((1 : ℝ) - 1 / 2) (1 + 1 / 2) := ⟨1, by constructor <;> norm_num⟩
    let c : arc 0 := ⟨(u.val : AddCircle (1 : ℝ)), ⟨u, rfl⟩⟩
    let d : arc 1 := ⟨(v.val : AddCircle (1 : ℝ)), ⟨v, rfl⟩⟩
    (chart h 0 (c, x)).val = (chart h 1 (d, h x)).val := by
  let u : Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := ⟨0, by constructor <;> norm_num⟩
  let v : Ioo ((1 : ℝ) - 1 / 2) (1 + 1 / 2) := ⟨1, by constructor <;> norm_num⟩
  have he : projection h (1, h x) = projection h (0, x) :=
    ((cyclic_cover h).2 (0, x) (1, h x)).mpr ⟨1, by simp⟩
  exact ((chart_coordinates h 0).2 u x).trans
    (he.symm.trans ((chart_coordinates h 1).2 v (h x)).symm)

-- Hatcher's Möbius band: the first end of the lower boundary edge is glued to the far end
-- of the upper edge, not back to the same edge.
private abbrev segment := Set.Icc (-1 : ℝ) 1
private def reflect : segment ≃ₜ segment where
  toFun x := ⟨-x.val, by constructor <;> linarith [x.2.1, x.2.2]⟩
  invFun x := ⟨-x.val, by constructor <;> linarith [x.2.1, x.2.2]⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.neg
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.neg

example : let lo : segment := ⟨-1, by constructor <;> norm_num⟩
    let hi : segment := ⟨1, by constructor <;> norm_num⟩
    cylinderMap reflect (1, hi) = cylinderMap reflect (0, lo) ∧
      cylinderMap reflect (1, lo) ≠ cylinderMap reflect (0, lo) := by
  let lo : segment := ⟨-1, by constructor <;> norm_num⟩
  let hi : segment := ⟨1, by constructor <;> norm_num⟩
  have flip : reflect lo = hi := Subtype.ext (by change -(-1 : ℝ) = 1; norm_num)
  have distinct : lo ≠ hi := fun e ↦ (by norm_num : (-1 : ℝ) ≠ 1) (congrArg Subtype.val e)
  refine ⟨((cylinder_presentation reflect).2 (0, lo) (1, hi)).mpr
    (Or.inr (Or.inl ⟨rfl, rfl, flip.symm⟩)), fun e ↦ ?_⟩
  rcases ((cylinder_presentation reflect).2 (0, lo) (1, lo)).mp e with h | h | h
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact distinct (h.2.2.trans flip)
  · exact one_ne_zero h.1

-- A non-involutive gluing distinguishes the inverse return from a forward application.
-- The constant-coordinate path for h(x) = 1+x starting at x=0 returns to -1, not +1.
example : let h := Homeomorph.addLeft (1 : ℝ)
    cylinderMap h (1, 0) = projection h (0, -1) ∧
      cylinderMap h (1, 0) ≠ projection h (0, 1) := by
  let h := Homeomorph.addLeft (1 : ℝ)
  obtain ⟨_, _, hret⟩ := positive_return h 0
  have ht : h.symm 0 = -1 := by change -(1 : ℝ) + 0 = -1; simp
  change cylinderMap h (1, 0) = projection h (0, -1) ∧ _
  change cylinderMap h (1, 0) = projection h (0, h.symm 0) at hret
  have hneg : cylinderMap h (1, 0) = projection h (0, -1) := ht ▸ hret
  refine ⟨hneg, fun he ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((cyclic_cover h).2 (0, 1) (0, -1)).mp (hneg.symm.trans he)
  have h₁ := congrArg Prod.fst hk
  change (0 : ℝ) = (k : ℝ) + 0 at h₁
  have h₀ : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
  have h₂ := congrArg Prod.snd hk
  change (-1 : ℝ) = (h ^ k) 1 at h₂
  simp only [h₀, zpow_zero, Homeomorph.one_apply] at h₂
  norm_num at h₂

end
