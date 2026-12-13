/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PeakResponse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval

open Set Filter Complex MathlibExt.PeakResponse
open scoped Topology ComplexConjugate

-- On [0,1], the peak of −x² is zero. For 0<t≤2 the point t/2 beats the old maximizer,
-- although the right derivative of the maximum is still zero.
example : let f := fun x : Set.Icc (0 : ℝ) 1 ↦ -(x.val^2)
    let g := fun x : Set.Icc (0 : ℝ) 1 ↦ x.val
    Tendsto (fun t : ℝ ↦ (sSup (Set.range (fun x ↦ f x+t*g x)) - sSup (Set.range f))/t)
      (𝓝[>] 0) (𝓝 0) ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 2, ∃ x, 0 < f x+t*g x := by
  let f := fun x : Set.Icc (0 : ℝ) 1 ↦ -(x.val^2)
  let g := fun x : Set.Icc (0 : ℝ) 1 ↦ x.val
  have M : IsGreatest (Set.range f) 0 := ⟨⟨0, by simp [f]⟩, fun _ ⟨x,e⟩ ↦ e ▸ neg_nonpos.mpr
    (sq_nonneg (x:ℝ))⟩
  constructor
  · have cf : Continuous f := (continuous_subtype_val.pow 2).neg
    apply (maximum_right_iff (f := f) (g := g) cf continuous_subtype_val 0).mpr
    rw [M.csSup_eq]; refine ⟨⟨0, by simp [f], rfl⟩, ?_⟩
    rintro _ ⟨x,h,rfl⟩; change -((x:ℝ)^2) = 0 at h; change (x:ℝ) ≤ 0; nlinarith
  · intro t ht; obtain ⟨pos, le⟩ := ht
    refine ⟨⟨t/2, by constructor <;> linarith⟩, ?_⟩
    change 0 < -(t/2)^2+t*(t/2); nlinarith [sq_pos_of_pos pos]

-- Jiří Lebl, Basic Analysis II, v6.3, §11.2, Exercise 11.2.3, p. 151 asks for the norm axioms
-- on continuous complex functions over a compact metric space. Use the existing norm and its
-- supremum formula; the derivative results are not needed for the axioms.
example {X : Type*} [MetricSpace X] [CompactSpace X] (f g : C(X, ℂ)) (c : ℂ) :
    (‖f‖ = ⨆ x, ‖f x‖) ∧ 0 ≤ ‖f‖ ∧ (‖f‖ = 0 ↔ f = 0) ∧ ‖c • f‖ = ‖c‖ * ‖f‖ ∧
      ‖f+g‖ ≤ ‖f‖+‖g‖ :=
  ⟨f.norm_eq_iSup_norm, norm_nonneg _, norm_eq_zero, norm_smul _ _, norm_add_le ..⟩

private def height (b : Bool) : ℝ := if b then 1 else 3
private def speed (b : Bool) : ℝ := if b then 90 else -2
private lemma height_max : sSup (Set.range height) = 3 := by
  apply IsGreatest.csSup_eq; refine ⟨⟨false,rfl⟩, ?_⟩
  rintro _ ⟨b,rfl⟩; cases b <;> norm_num [height]

-- A much larger perturbation at the lower of two points does not contribute to the derivative.
example : Tendsto (fun t : ℝ ↦ (sSup (Set.range (fun x ↦ height x+t*speed x))-3)/t)
    (𝓝[>] 0) (𝓝 (-2)) := by
  rw [← height_max]; apply (maximum_right_iff (f := height) (g := speed)
    continuous_of_discreteTopology continuous_of_discreteTopology _).mpr
  rw [height_max]; refine ⟨⟨false, rfl, rfl⟩, ?_⟩
  rintro _ ⟨b,h,rfl⟩; cases b <;> norm_num [height,speed] at *

-- Conversely the reported right slope must be realized at an actual maximizing point.
example {d : ℝ} (h : Tendsto (fun t : ℝ ↦ (sSup (Set.range (fun x ↦ height x+t*speed x))-3)/t)
    (𝓝[>] 0) (𝓝 d)) : d = -2 := by
  rw [← height_max] at h
  obtain ⟨b,hb,rfl⟩ := ((maximum_right_iff (f := height) (g := speed)
    continuous_of_discreteTopology continuous_of_discreteTopology d).mp h).1
  rw [height_max] at hb; cases b <;> norm_num [height,speed] at *

private noncomputable def signed : C(Bool, ℂ) :=
  ⟨fun b ↦ if b then (1 : ℂ) else -1, continuous_of_discreteTopology⟩

private lemma phase_one {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re = 1) : z = 1 := by
  apply Complex.ext hr
  have H := Complex.sq_norm_sub_sq_re z; rw [hz,hr] at H; norm_num at H
  simpa only [Complex.one_im] using (by nlinarith : z.im = 0)

private lemma max_signed : IsGreatest {y : ℝ | ∃ x : Bool, ∃ z : ℂ, ‖z‖ = 1 ∧
    ((1 : C(Bool, ℂ)) x * conj z).re = ‖(1 : C(Bool, ℂ))‖ ∧ (signed x * conj z).re = y} 1 := by
  refine ⟨⟨true,1,by simp,by simp,by simp [signed]⟩, ?_⟩
  rintro _ ⟨x,z,hz,hr,rfl⟩; have eq := phase_one hz (by simpa using hr)
  subst z; cases x <;> norm_num [signed]

-- Both points maximize the base norm; the positive and negative perturbations make a cusp.
example : Tendsto (fun t : ℝ ↦ (‖(1 : C(Bool, ℂ))+t • signed‖-1)/t) (𝓝[>] 0) (𝓝 1) ∧
    ¬ ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ ‖(1 : C(Bool, ℂ))+t • signed‖) d 0 := by
  refine ⟨by simpa only [norm_one] using (norm_right_iff _ _ _).mpr max_signed, ?_⟩
  rintro ⟨d,hd⟩; have A := (norm_deriv_iff _ _ _).mp hd
  have P := A true 1 (by simp) (by simp); have N := A false 1 (by simp) (by simp)
  norm_num [signed] at P N; linarith

-- Purely imaginary motion at the constant one is tangential: the two-sided derivative is zero.
example : HasDerivAt (fun t : ℝ ↦ ‖(1 : C(Bool, ℂ))+t • ContinuousMap.const Bool I‖) 0 0 := by
  apply (norm_deriv_iff ..).mpr; intro x z hz hr
  rw [phase_one hz (by simpa using hr)]; simp

-- The same cusp still has right slope one when the directions vary in the uniform norm.
example {v : ℕ → C(Bool, ℂ)} (hv : Tendsto v atTop (𝓝 signed)) :
    Tendsto (fun n : ℕ ↦ (‖(1 : C(Bool, ℂ)) + (1/((n:ℝ)+1)) • v n‖-1) / (1/((n:ℝ)+1)))
      atTop (𝓝 1) := by
  simpa only [norm_one] using norm_response_moving _ _ max_signed
    (fun n ↦ by positivity : ∀ n : ℕ, 0 < 1/((n:ℝ)+1)) tendsto_one_div_add_atTop_nhds_zero_nat hv

-- At the zero function, all the phases are active. Recover the maximum phase pairing from the
-- actual right limit ‖g‖, with no nonzero-peak assumption.
example (g : C(Bool, ℂ)) : IsGreatest {y : ℝ | ∃ x : Bool, ∃ z : ℂ,
    ‖z‖ = 1 ∧ ((0 : C(Bool, ℂ)) x * conj z).re = ‖(0 : C(Bool, ℂ))‖ ∧ (g x * conj z).re = y}
    ‖g‖ := by
  apply (norm_right_iff _ _ _).mp; apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  have pos : 0 < t := ht
  simp [norm_smul, Real.norm_of_nonneg pos.le, pos.ne', mul_div_cancel_left₀]
