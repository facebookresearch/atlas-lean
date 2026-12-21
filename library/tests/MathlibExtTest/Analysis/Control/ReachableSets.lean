/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.ReachableSets
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Tests for orbits, stable sets and reachable sets of families of vector fields.

The examples live on the real line:

* the constant field `1` has forward orbit `[x, ∞)` from `x`;
* the fields `a`, `a ∈ [-1, 1]`, reach every point, so the whole line is controllable, while the
  fields `a`, `a ∈ [0, 1]`, only move to the right, so no interval `[x, y]` with `x < y` is
  controllable for them;
* for the field `-x`, every point lies in the stable set of `0` and only `0` in its unstable set;
* the trajectory `t ↦ min t (2 - t)` follows the field `1` on `[0, 1]` and `-1` afterwards, under
  the piecewise-constant input switching from `1` to `-1` at time `1`, and its point at time `2`,
  back at `0`, lies in the reachable set of `0`.
-/

open Set Filter Topology MathlibExt.Analysis.Control

namespace MathlibExtTest.Analysis.Control.ReachableSets

/-- A solution of the constant scalar field `a` on `[0, t]` moves at speed `a`. -/
theorem eq_of_isIntegralCurveOn_const {γ : ℝ → ℝ} {a t : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ _ => a) (Icc 0 t)) :
    ∀ s ∈ Icc 0 t, γ s = γ 0 + a * s := by
  refine eq_of_has_deriv_right_eq (f' := fun _ => a) (fun s hs => ?_) (fun s _ => ?_)
    hγ.continuousOn (by fun_prop) (by simp)
  · exact (hγ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  · simpa using ((hasDerivAt_id s).const_mul a).const_add (γ 0) |>.hasDerivWithinAt

/-- The straight line `s ↦ x + a s` solves the constant scalar field `a`. -/
theorem isIntegralCurveOn_line (x a : ℝ) (s : Set ℝ) :
    IsIntegralCurveOn (fun r => x + a * r) (fun _ _ => a) s := fun r _ => by
  simpa using ((hasDerivAt_id r).const_mul a).const_add x |>.hasDerivWithinAt

/-- A curve that agrees on `S` with a straight line `r ↦ x + a r` solves the constant scalar field
`a` on `S`. -/
theorem isIntegralCurveOn_of_eqOn_line {f : ℝ → ℝ} {x a : ℝ} {S : Set ℝ}
    (h : ∀ r ∈ S, f r = x + a * r) : IsIntegralCurveOn f (fun _ _ => a) S := fun r hr =>
  ((isIntegralCurveOn_line x a S) r hr).congr (fun s hs => h s hs) (h r hr)

/-- The forward orbit of `x` under the constant field `1` is `[x, ∞)`. -/
example (x : ℝ) : forwardOrbit (fun _ : ℝ => (1 : ℝ)) x = Ici x := by
  ext y
  constructor
  · rintro ⟨t, ht, γ, hγ, h0, rfl⟩
    have := eq_of_isIntegralCurveOn_const hγ t ⟨ht, le_rfl⟩
    simp only [mem_Ici]
    linarith
  · intro hy
    exact ⟨y - x, sub_nonneg.2 hy, fun r => x + 1 * r, isIntegralCurveOn_line x 1 _, by simp,
      by simp⟩

/-- The fields `a`, `a ∈ [-1, 1]`, reach every point of the line from every point. -/
theorem reachableSet_symmetric (x : ℝ) :
    reachableSet (fun (a : ℝ) (_ : ℝ) => a) (Icc (-1) 1) x = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases le_total x y with hxy | hyx
  · refine forwardOrbit_subset_reachableSet (F := fun (a : ℝ) (_ : ℝ) => a)
      (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) x
      ⟨y - x, sub_nonneg.2 hxy, fun r => x + 1 * r, isIntegralCurveOn_line x 1 _, by simp, by ring⟩
  · refine forwardOrbit_subset_reachableSet (F := fun (a : ℝ) (_ : ℝ) => a)
      (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num) x
      ⟨x - y, sub_nonneg.2 hyx, fun r => x + -1 * r, isIntegralCurveOn_line x (-1) _, by simp,
        by ring⟩

/-- So the whole line is controllable for the fields `a`, `a ∈ [-1, 1]`. -/
example : IsControllableSet (fun (a : ℝ) (_ : ℝ) => a) (Icc (-1) 1) univ := fun x _ => by
  rw [reachableSet_symmetric]

/-- The fields `a`, `a ∈ [0, 1]`, only move to the right. -/
theorem reachableSet_nonneg_subset (x : ℝ) :
    reachableSet (fun (a : ℝ) (_ : ℝ) => a) (Icc 0 1) x ⊆ Ici x := by
  intro y hy
  induction hy with
  | refl => exact mem_Ici.2 le_rfl
  | tail _ hstep ih =>
    obtain ⟨a, ha, t, ht, γ, hγ, h0, rfl⟩ := hstep
    have := eq_of_isIntegralCurveOn_const hγ t ⟨ht, le_rfl⟩
    simp only [mem_Ici] at ih ⊢
    nlinarith [ha.1]

/-- So no interval `[x, y]` with `x < y` is controllable for the fields `a`, `a ∈ [0, 1]`: `y`
does not reach `x`. -/
example {x y : ℝ} (hxy : x < y) :
    ¬ IsControllableSet (fun (a : ℝ) (_ : ℝ) => a) (Icc 0 1) (Icc x y) := fun h => by
  have := reachableSet_nonneg_subset y (h y ⟨hxy.le, le_rfl⟩ ⟨le_rfl, hxy.le⟩)
  exact absurd (mem_Ici.1 this) (not_le.2 hxy)

/-- Every point lies in the stable set of `0` for the field `-x`: `t ↦ x e^{-t}` converges to
`0`. -/
example (x : ℝ) : x ∈ stableSet (fun y : ℝ => -y) 0 := by
  refine ⟨fun t => x * Real.exp (-t), fun t _ => ?_, by simp, ?_⟩
  · have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul x
    convert h.hasDerivWithinAt using 1
    simp only [Function.comp_apply]
    ring
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul x

/-- The equilibrium `0` lies in its own unstable set for the field `-x`. -/
example : (0 : ℝ) ∈ unstableSet (fun y : ℝ => -y) 0 := self_mem_unstableSet (by simp)

/-- Only `0` lies in the unstable set of `0` for the field `-x`: a solution on `(-∞, 0]` is
`t ↦ x e^{-t}`, which stays at least `|x|` in absolute value. -/
example (x : ℝ) (hx : x ∈ unstableSet (fun y : ℝ => -y) 0) : x = 0 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := hx
  -- `γ t e^t` is constant on `(-∞, 0]`
  have hconst : ∀ t ≤ 0, γ t * Real.exp t = γ 0 := by
    intro t ht
    have hcont : ContinuousOn (fun s => γ s * Real.exp s) (Icc t 0) :=
      (hγ.continuousOn.mono fun s (hs : s ∈ Icc t 0) => (hs.2 : s ∈ Iic 0)).mul
        Real.continuous_exp.continuousOn
    have hderiv : ∀ s ∈ Ico t 0, HasDerivWithinAt (fun s => γ s * Real.exp s) 0 (Ici s) s := by
      intro s hs
      have hγs : HasDerivWithinAt γ (-γ s) (Ici s) s :=
        (hγ s (show s ∈ Iic 0 from hs.2.le)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE_of_mem hs) fun r hr => (hr.2 : r ∈ Iic 0))
      convert hγs.mul (Real.hasDerivAt_exp s).hasDerivWithinAt using 1
      ring
    simpa using (constant_of_has_deriv_right_zero hcont hderiv 0 ⟨ht, le_rfl⟩).symm
  by_contra h0
  have hpos : 0 < |γ 0| := abs_pos.2 h0
  have hev := (hlim.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < |γ 0| by simpa using hpos)))
  obtain ⟨t, ht⟩ := (hev.and (eventually_le_atBot 0)).exists
  have h1 : |γ t| * Real.exp t = |γ 0| := by
    rw [← hconst t ht.2, abs_mul, abs_of_pos (Real.exp_pos t)]
  have h2 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht.2
  nlinarith [abs_nonneg (γ t), Real.exp_pos t, ht.1]

/-- The input `1` before time `1` and `-1` afterwards. -/
noncomputable def switchInput (t : ℝ) : ℝ := if t < 1 then 1 else -1

/-- The trajectory `t ↦ min t (2 - t)` under `switchInput`, from `0`. -/
noncomputable def switchPath (t : ℝ) : ℝ := if t ≤ 1 then t else 2 - t

/-- The switching times `0, 1, 2, …` make `switchInput` piecewise constant, and `switchPath`
follows the field of the input on each switching interval. -/
theorem isPiecewiseConstantTrajectory_switchPath :
    IsPiecewiseConstantTrajectory (fun (a : ℝ) (_ : ℝ) => a) switchInput switchPath := by
  refine ⟨fun j => (j : ℝ), ⟨by simp, Nat.strictMono_cast, tendsto_natCast_atTop_atTop,
    fun j t ht => ?_⟩, fun j => ?_⟩
  · simp only [mem_Ico] at ht
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [switchInput, show t < 1 by simpa using ht.2]
    · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      simp [switchInput, not_lt.2 (h1.trans ht.1), not_lt.2 h1]
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : switchInput ((0 : ℕ) : ℝ) = 1 := by simp [switchInput]
      rw [this]
      refine isIntegralCurveOn_of_eqOn_line (x := 0) fun r hr => ?_
      have : r ≤ 1 := by simpa using hr.2
      simp [switchPath, this]
    · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have : switchInput (j : ℝ) = -1 := by simp [switchInput, not_lt.2 h1]
      rw [this]
      refine isIntegralCurveOn_of_eqOn_line (x := 2) fun r hr => ?_
      rcases eq_or_lt_of_le (h1.trans hr.1) with h | h
      · simp [switchPath, ← h]; norm_num
      · simp [switchPath, not_le.2 h]; ring

/-- The point of `switchPath` at time `2` is `0` again, and it lies in the reachable set of the
fields `a`, `a ∈ [-1, 1]`, from `switchPath 0 = 0`. -/
example : switchPath 2 = 0 ∧
    switchPath 2 ∈ reachableSet (fun (a : ℝ) (_ : ℝ) => a) (Icc (-1) 1) (switchPath 0) := by
  refine ⟨by norm_num [switchPath], isPiecewiseConstantTrajectory_switchPath.mem_reachableSet
    (fun t _ => ?_) (by norm_num)⟩
  unfold switchInput
  split_ifs <;> norm_num

end MathlibExtTest.Analysis.Control.ReachableSets
