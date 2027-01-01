/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.SystemsBiology.FoldOrientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Ring

open Set Filter NormedSpace FoldOrientation
open scoped Topology

namespace FoldOrientationTest
noncomputable section

-- In the family x' = x² − a the fold is (x,a,b) = (0,0,b), with positive flow on both sides.
private def fold : Curve ℝ ℝ where
  field θ x := x ^ 2 - θ.1
  smooth := by unfold Function.uncurry; fun_prop
  site b := (0, 0, b)
  embedded := (isEmbedding_prodMkRight (0 : ℝ)).comp (isEmbedding_prodMkRight (0 : ℝ))
  rest := by simp
  cusps := ∅
  direction _ := 1

private def foldChart (p : ℝ) : fold.Chart p where
  arc := (Homeomorph.addRight p).toOpenPartialHomeomorph
  center := zero_add p
  δ := 1
  pos := one_pos
  domain := fun _ _ => trivial
  state _ h := h
  speed _ h := h ^ 2
  continuous := by unfold Function.uncurry; fun_prop
  base := fun _ _ => rfl
  injective := fun _ _ _ _ _ _ e => e
  regular := fun _ _ _ _ => differentiableAt_id
  along := by intros; simp [continuousAt_const]
  frame := by simp [continuousAt_const]
  nonzero := by simp
  spans := by
    intro t _
    ext r
    simp [Curve.line, fold]
  flow := by simp [fold]
  oriented := by
    intro t _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change (1 : ℝ) = normalize (h ^ 2 - 0)
    rw [sub_zero, normalize, Real.norm_eq_abs, abs_of_pos (sq_pos_iff.mpr hh), smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 hh)]

private def surface : fold.equilibria ≃ₜ Parameters where
  toFun z := (z.val.1, z.val.2.2)
  invFun y := ⟨(y.1, y.1 ^ 2, y.2), sub_self _⟩
  left_inv := by
    rintro ⟨⟨x, a, b⟩, h⟩
    change x ^ 2 - a = 0 at h
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (sub_eq_zero.mp h) rfl)
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma ordinary (p : ℝ) : (foldChart p).Ordinary := by
  refine ⟨fun _ _ => notMem_empty _, surface.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl _, ?_, fun _ _ => rfl, fun _ _ _ _ _ => trivial⟩
  rintro ⟨⟨x, a, b⟩, h⟩ _
  change x ^ 2 - a = 0 at h
  exact ⟨trivial, Prod.ext (sub_eq_zero.mp h).symm rfl⟩

example : fold.switches.encard = 0 := by
  have h : fold.HasLocalModels :=
    ⟨fun _ hp => (notMem_empty _ hp).elim, fun p _ _ _ _ => ⟨foldChart p, ordinary p⟩⟩
  rw [← fold.cusp_count_eq_switch_count h]
  exact encard_empty

-- At the double root t of x³ − 3t² x + 2t³, the limiting directions for t < 0 and t > 0
-- are opposite. The direction assigned at t = 0 itself plays no role.
private def cubic : Curve ℝ ℝ where
  field θ x := x ^ 3 + θ.1 * x + θ.2
  smooth := by unfold Function.uncurry; fun_prop
  site t := (t, -3 * t ^ 2, 2 * t ^ 3)
  embedded := isEmbedding_graph (by fun_prop)
  rest := by intro t; ring
  cusps := {0}
  direction t := normalize (3 * t)

private def cubicChart : cubic.Chart 0 where
  arc := OpenPartialHomeomorph.refl ℝ
  center := rfl
  δ := 1
  pos := one_pos
  domain := fun _ _ => trivial
  state t h := t + h
  speed t h := (t + h) ^ 3 + -3 * t ^ 2 * (t + h) + 2 * t ^ 3
  continuous := by unfold Function.uncurry; fun_prop
  base := fun t _ => add_zero t
  injective := fun _ _ _ _ _ _ e => add_left_cancel e
  regular := by intros; fun_prop
  along := by intros; simp [continuousAt_const]
  frame := by simp [continuousAt_const]
  nonzero := by simp
  spans := by
    intro t _
    ext r
    have d : deriv (fun x : ℝ => x ^ 3 + -3 * t ^ 2 * x + 2 * t ^ 3) t = 0 := by
      rw [deriv_add_const, deriv_fun_add (by fun_prop) (by fun_prop), deriv_pow_field,
        deriv_const_mul_id]
      norm_num
    change fderiv ℝ (fun x : ℝ => x ^ 3 + -3 * t ^ 2 * x + 2 * t ^ 3) t r = 0 ↔
      r ∈ range (fun s : ℝ => s • deriv (fun h => t + h) 0)
    rw [fderiv_eq_deriv_mul, d]
    simp
  flow := by simp [cubic]
  oriented := by
    intro t _ ht
    have ne : 3 * t ≠ 0 := mul_ne_zero (by norm_num) ht
    have hc : ContinuousAt (fun h : ℝ => 3 * t + h) 0 := by fun_prop
    have hn : ContinuousAt (fun h : ℝ => normalize (3 * t + h)) 0 :=
      (hc.norm.inv₀ (norm_ne_zero_iff.mpr (by simpa using ne))).smul hc
    rw [ContinuousAt, add_zero] at hn
    refine (hn.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change normalize (3 * t + h) = normalize ((t + h) ^ 3 + -3 * t ^ 2 * (t + h) + 2 * t ^ 3)
    rw [show (t + h) ^ 3 + -3 * t ^ 2 * (t + h) + 2 * t ^ 3 = h ^ 2 • (3 * t + h) by
      rw [smul_eq_mul]; ring, normalize_smul_of_pos (sq_pos_iff.mpr hh)]

example : 0 ∈ cubic.switches := by
  apply cubicChart.cusp_switch
  refine ⟨fun _ _ h => h, 1, OpenPartialHomeomorph.refl _, Or.inl rfl, ?_⟩
  intro t _
  refine ⟨trivial, ?_, ?_⟩
  · change 3 * 1 * t ^ 2 + -3 * t ^ 2 = 0
    ring
  · intro h _
    simp [cubicChart, cubic]

end
end FoldOrientationTest
