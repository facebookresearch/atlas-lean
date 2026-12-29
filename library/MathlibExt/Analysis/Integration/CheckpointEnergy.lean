/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The energy cost of a prescribed partial integral

Prescribing a partial integral and the full integral fixes the average velocity on each
of two intervals. The least squared-speed energy is attained by these constant velocities.
In a Hilbert space this identifies the entire set of reachable partial integrals as a ball.
-/

public section

open Set MeasureTheory

namespace CheckpointEnergy

variable {E : Type*} [NormedAddCommGroup E]

/-- **A partial line integral is continuously differentiable on the closed interval.**
Let $\gamma:[0,1]\to E$ be a continuously differentiable path in a real normed space, and let
$\omega$ be a continuous real-valued one-form on its image. The function
$t\mapsto\int_0^t\omega_{\gamma(s)}(\gamma'(s))\,ds$ is continuously differentiable on $[0,1]$,
using one-sided derivatives at the endpoints.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise 9.2.8,
p. 81; the normed-space version does not require a nonvanishing velocity. -/
theorem partial_line_integral [NormedSpace ℝ E] {γ : ℝ → E} {ω : E → E →L[ℝ] ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hω : ContinuousOn ω (γ '' Icc 0 1)) :
    ContDiffOn ℝ 1 (fun t => ∫ s in (0 : ℝ)..t, ω (γ s) (derivWithin γ (Icc 0 1) s)) (Icc 0 1) := by
  let f (s : ℝ) := ω (γ s) (derivWithin γ (Icc 0 1) s)
  have hf : ContinuousOn f (Icc 0 1) := (hω.comp hγ.continuousOn (mapsTo_image _ _)).clm_apply
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  let F := f ∘ Subtype.val ∘ projIcc (0 : ℝ) 1 zero_le_one
  have hF : Continuous F := hf.domRestrict.comp continuous_projIcc
  have hD (t : ℝ) := (hF.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hC : ContDiff ℝ 1 (fun t => ∫ s in (0 : ℝ)..t, F s) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hD t).differentiableAt, ?_⟩
    rw [show deriv (fun t => ∫ s in (0 : ℝ)..t, F s) = F from funext fun t => (hD t).deriv]
    exact hF
  refine hC.contDiffOn.congr fun t ht => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  change f s = f (projIcc 0 1 zero_le_one s)
  rw [projIcc_of_mem zero_le_one (show s ∈ Icc 0 1 from ⟨hs.1, hs.2.trans ht.2⟩)]

private theorem one_leg [NormedSpace ℝ E] [_hE : CompleteSpace E] {a b : ℝ} (hab : a < b)
    {v : ℝ → E} (hv : IntervalIntegrable v volume a b)
    (hq : IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume a b) :
    ‖∫ s in a..b, v s‖ ^ 2 / (b - a) ≤ ∫ s in a..b, ‖v s‖ ^ 2 := by
  let N := ‖∫ s in a..b, v s‖
  let m := N / (b - a)
  have hm : 0 ≤ m := div_nonneg (norm_nonneg _) (sub_nonneg.mpr hab.le)
  have hN := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume) hab.le
  have h := intervalIntegral.integral_mono (μ := volume) hab.le
    ((hv.norm.const_mul (2 * m)).sub (intervalIntegrable_const (c := m ^ 2))) hq
    (fun s => by change 2 * m * ‖v s‖ - m ^ 2 ≤ ‖v s‖ ^ 2; nlinarith [sq_nonneg (‖v s‖ - m)])
  rw [intervalIntegral.integral_sub (hv.norm.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  have H := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * m by positivity)
  change 2 * m * N ≤ _ at H
  have he : m * (b - a) = N := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  change N ^ 2 / (b - a) ≤ _
  calc N ^ 2 / (b - a) = m * N := by dsimp [m]; ring
    _ ≤ _ := by nlinarith only [h, H, congrArg (m * ·) he]

private theorem step_eq {V : Type*} {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (u v : V) :
    (uIoo a t).EqOn (fun s : ℝ => if s ≤ t then u else v) (fun _ => u) ∧
    (uIoo t b).EqOn (fun s : ℝ => if s ≤ t then u else v) (fun _ => v) := by
  rw [uIoo_of_le hat, uIoo_of_le htb]
  exact ⟨fun s hs => ite_eq_left hs.2.le, fun s hs => ite_eq_right hs.1.not_ge⟩

/-- **Least energy for fixed partial and total integrals in a Banach space.**
Let $0<t<1$ and let $x,y$ belong to a real Banach space. Among integrable velocities $v$ on
$[0,1]$ with integrable squared norm, $\int_0^t v=x$ and $\int_0^1 v=y$, the minimum of
$\int_0^1\lVert v\rVert^2$ is $\lVert x\rVert^2/t+\lVert y-x\rVert^2/(1-t)$.

Source: proved here. -/
theorem least_energy [NormedSpace ℝ E] [_hE : CompleteSpace E] {t : ℝ} (ht : t ∈ Ioo 0 1)
    (x y : E) :
    IsLeast {e : ℝ | ∃ v : ℝ → E, IntervalIntegrable v volume 0 1 ∧
      IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume 0 1 ∧ (∫ s in (0 : ℝ)..t, v s) = x ∧
      (∫ s in (0 : ℝ)..1, v s) = y ∧ e = ∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2}
      (‖x‖ ^ 2 / t + ‖y - x‖ ^ 2 / (1 - t)) := by
  let a := t⁻¹ • x
  let b := (1 - t)⁻¹ • (y - x)
  let v (s : ℝ) := if s ≤ t then a else b
  obtain ⟨hl, hr⟩ := step_eq ht.1.le ht.2.le a b
  have vl : IntervalIntegrable v volume 0 t := intervalIntegrable_const.congr_uIoo hl.symm
  have vr : IntervalIntegrable v volume t 1 := intervalIntegrable_const.congr_uIoo hr.symm
  have ql : (uIoo 0 t).EqOn (fun s => ‖v s‖ ^ 2) (fun _ => ‖a‖ ^ 2) := fun s hs =>
    congrArg (fun z : E => ‖z‖ ^ 2) (hl hs)
  have qr : (uIoo t 1).EqOn (fun s => ‖v s‖ ^ 2) (fun _ => ‖b‖ ^ 2) := fun s hs =>
    congrArg (fun z : E => ‖z‖ ^ 2) (hr hs)
  have hql := (intervalIntegrable_const (μ := volume)).congr_uIoo ql.symm
  have hqr := (intervalIntegrable_const (μ := volume)).congr_uIoo qr.symm
  constructor
  · have hleft : (∫ s in (0 : ℝ)..t, v s) = x := by
      rw [intervalIntegral.integral_congr_uIoo hl, intervalIntegral.integral_const, sub_zero]
      exact smul_inv_smul₀ ht.1.ne' x
    have hright : (∫ s in t..1, v s) = y - x := by
      rw [intervalIntegral.integral_congr_uIoo hr, intervalIntegral.integral_const]
      exact smul_inv_smul₀ (sub_pos.mpr ht.2).ne' _
    refine ⟨v, vl.trans vr, hql.trans hqr, hleft, ?_, ?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals vl vr, hleft, hright]; abel
    · rw [← intervalIntegral.integral_add_adjacent_intervals hql hqr,
        intervalIntegral.integral_congr_uIoo ql, intervalIntegral.integral_congr_uIoo qr]
      simp [a, b, intervalIntegral.integral_const, norm_smul, abs_of_pos ht.1,
        abs_of_pos (sub_pos.mpr ht.2), smul_eq_mul]; field_simp
  · rintro _ ⟨v, hv, hq, hx, hy, rfl⟩
    have hL : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2.le
    have hR : uIcc t 1 ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1.le
    have hvL := hv.mono_set hL; have hvR := hv.mono_set hR
    have hqL := hq.mono_set hL; have hqR := hq.mono_set hR
    have he := intervalIntegral.integral_add_adjacent_intervals hvL hvR
    rw [hx, hy] at he
    have hright : (∫ s in t..1, v s) = y - x := by rw [← he]; abel
    have hl := one_leg ht.1 hvL hqL; have hr := one_leg ht.2 hvR hqR
    rw [hx, sub_zero] at hl; rw [hright] at hr
    rw [← intervalIntegral.integral_add_adjacent_intervals hqL hqR]; exact add_le_add hl hr

/-- **Reachable partial integrals under a fixed energy budget.**
Fix $0<t<1$, a total integral $y$ in a real Hilbert space, and a real energy budget $M$.
A vector $x$ occurs as the integral up to $t$ of an integrable velocity with total integral $y$
and squared-norm integral at most $M$ if and only if
$\lVert x-ty\rVert^2\le t(1-t)(M-\lVert y\rVert^2)$. Integrability of the squared norm is required.

Source: proved here. -/
theorem reachable_iff [InnerProductSpace ℝ E] [_hE : CompleteSpace E] {t : ℝ} (ht : t ∈ Ioo 0 1)
    (x y : E) (M : ℝ) :
    (∃ v : ℝ → E, IntervalIntegrable v volume 0 1 ∧
      IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume 0 1 ∧ (∫ s in (0 : ℝ)..t, v s) = x ∧
      (∫ s in (0 : ℝ)..1, v s) = y ∧ (∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2) ≤ M) ↔
      ‖x - t • y‖ ^ 2 ≤ t * (1 - t) * (M - ‖y‖ ^ 2) := by
  have h := least_energy ht x y
  have hE : (‖x‖ ^ 2 / t + ‖y - x‖ ^ 2 / (1 - t)) * (t * (1 - t)) =
      ‖x - t • y‖ ^ 2 + (t * (1 - t)) * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1, real_inner_comm y x]
    field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']; ring
  have hpos := mul_pos ht.1 (sub_pos.mpr ht.2)
  constructor
  · rintro ⟨v, hv, hq, hx, hy, hm⟩
    have he := (h.2 ⟨v, hv, hq, hx, hy, rfl⟩).trans hm
    linarith only [mul_le_mul_of_nonneg_right he hpos.le, hE]
  · intro hh; obtain ⟨v, hv, hq, hx, hy, he⟩ := h.1
    refine ⟨v, hv, hq, hx, hy, ?_⟩
    rw [← he, ← mul_le_mul_iff_left₀ hpos]; nlinarith only [hh, hE]

end CheckpointEnergy
