/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Reaction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.PDE.HeatKernelContinuity
import MathlibExt.Analysis.PDE.HeatKernelInitialValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat comparison and a steep tail

Heat flow supplies lower and upper bounds for the solution. Applying comparison to a
spatial difference also controls its slope at time one. The right cutoff in the initial
data then gives a logarithmic slope estimate without assuming any initial derivatives.
-/

open Set Filter Topology MeasureTheory
open MathlibExt.Analysis.PDE.HeatKernel
open Domains.Biology.CancerGenomics.StemCellSlowManifold

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {u₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {d x y t a b h : ℝ}

/-- The equation `uₜ - d uₓₓ = b` at `(x,t)`, with separate derivatives. -/
@[expose] public def Parabolic (u : ℝ → ℝ → ℝ) (d x t b : ℝ) : Prop :=
  ∃ q : ℝ, Second (fun z => u z t) x q ∧ HasDerivAt (u x) (d * q + b) t

/-- Subtraction of two equations with the same diffusion coefficient. -/
public theorem Parabolic.sub (hu : Parabolic u d x t a) (hv : Parabolic v d x t b) :
    Parabolic (fun z s => u z s - v z s) d x t (a - b) := by
  obtain ⟨p, hp, dp⟩ := hu
  obtain ⟨q, hq, dq⟩ := hv
  exact ⟨_, hp.sub hq, by convert dp.fun_sub dq using 1; ring⟩

/-- Translate the spatial coordinate by a constant. -/
public theorem Parabolic.shift (hu : Parabolic u d (x + h) t a) :
    Parabolic (fun z s => u (z + h) s) d x t a := by
  obtain ⟨q, ⟨g, hg, dg⟩, dt⟩ := hu
  refine ⟨q, ⟨fun z => g (z + h), ?_, dg.comp_add_const x h⟩, dt⟩
  have he : Tendsto (fun z => z + h) (𝓝 x) (𝓝 (x + h)) := tendsto_id.add_const _
  filter_upwards [he.eventually hg] with z hz using hz.comp_add_const z h

private theorem exponential (hu : Parabolic u d x t 0) (r : ℝ) :
    Parabolic (fun z s => Real.exp (r * s) * u z s) d x t (r * (Real.exp (r * t) * u x t)) := by
  obtain ⟨q, hq, dt⟩ := hu
  refine ⟨_, hq.const_mul (Real.exp (r * t)), ?_⟩
  convert (((hasDerivAt_id' t).const_mul r).exp.fun_mul dt) using 1
  ring

/-- Continuity on the closed upper half-plane. -/
@[expose] public def OnHalf (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)

/-- Let `u,v` be continuous on the upper half-plane, with `u ≤ v` initially and `u - v`
bounded above on finite time intervals. Where `t > 0` and `u > v`, suppose their separate
parabolic equations with diffusion `d > 0` have source terms `A,B` with `A - B ≤ L (u - v)`
for a fixed `L ≥ 0`. Then `u ≤ v` throughout the upper half-plane. -/
public theorem compare_half {L : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hu : OnHalf u) (hv : OnHalf v)
    (h₀ : ∀ z, u z 0 ≤ v z 0)
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ z s, 0 ≤ s → s ≤ T → u z s - v z s ≤ M)
    (he : ∀ z s, 0 < s → v z s < u z s → ∃ A B, Parabolic u d z s A ∧
      Parabolic v d z s B ∧ A - B ≤ L * (u z s - v z s)) (x t : ℝ) (ht : 0 ≤ t) :
    u x t ≤ v x t := by
  let S := (univ : Set ℝ) ×ˢ Ici (0 : ℝ)
  apply sub_nonpos.mp
  refine scalarComparison (w := fun x t => u x t - v x t) hd hL
    (isClosed_univ.prod isClosed_Ici) (a := 0) (fun _ _ h => h.2)
    (ContinuousOn.sub hu hv) ?_ ?_ x t ⟨trivial, ht⟩
  · intro T
    obtain ⟨M, hm⟩ := hb T
    exact ⟨M, fun z s hs => hm z s hs.2⟩
  intro z s hs hp
  have hst : 0 < s := (show 0 ≤ s from hs.2).lt_of_ne (by
    rintro rfl
    exact (sub_pos.mp hp).not_ge (h₀ z))
  obtain ⟨A, B, hA, hB, hAB⟩ := he z s hst (sub_pos.mp hp)
  obtain ⟨q, hq, dt⟩ := hA.sub hB
  exact ⟨prod_mem_nhds univ_mem (Ici_mem_nhds hst), _, q, dt, hq, add_le_add_right hAB _⟩

/-- An invasion datum and a solution valued in `[0,1]` on the closed upper half-plane,
continuous there and satisfying the reaction equation at positive times. -/
public structure Evolution (P : Law) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  data : IsInvasionData u₀
  cont : OnHalf u
  initial : ∀ x, u x 0 = u₀ x
  range : ∀ x t, 0 ≤ t → u x t ∈ Icc (0 : ℝ) 1
  equation : ∀ x t, 0 < t → Parabolic u P.d x t (P.f (u x t))

namespace Evolution

/-- A classical solution with invasion data satisfies the equation for any law agreeing
with the reduced reaction on the unit interval and having the same diffusion. -/
public theorem of_reduced {F : VolumeLimitation} {α : ℝ}
    (he : EqOn P.f (reaction F α) (Icc 0 1)) (h₀ : IsInvasionData u₀)
    (hu : IsReducedSolution F α P.d u₀ u) : Evolution P u₀ u := by
  obtain ⟨hc, hi, hr, hd⟩ := hu
  refine ⟨h₀, hc, hi, hr, ?_⟩
  intro x t ht
  obtain ⟨hs, dt⟩ := hd t ht
  rw [he (hr x t ht.le)]
  exact ⟨_, ⟨_, Eventually.of_forall fun z => (hs.differentiable (by norm_num) z).hasDerivAt,
    (hs.differentiable_deriv_two x).hasDerivAt⟩, dt x⟩

/-- At each nonnegative time the solution is continuous in space. -/
public theorem continuous (hu : Evolution P u₀ u) (ht : 0 ≤ t) : Continuous (fun x => u x t) :=
  ContinuousOn.comp_continuous hu.cont (f := fun x => (x, t)) (by fun_prop)
    (fun _ => ⟨trivial, ht⟩)

private theorem translate {w : ℝ → ℝ → ℝ} (hw : OnHalf w) (h : ℝ) :
    OnHalf (fun z s => w (z + h) s) := by
  unfold OnHalf at *
  exact hw.comp (f := fun p : ℝ × ℝ => (p.1 + h, p.2))
    (by fun_prop) (fun _ hp => ⟨trivial, hp.2⟩)

/-- Nonincreasing initial data remain nonincreasing at each nonnegative time. -/
public theorem antitone (hu : Evolution P u₀ u) (ht : 0 ≤ t) : Antitone (fun x => u x t) := by
  intro x y hxy
  let h := y - x
  have hh : 0 ≤ h := sub_nonneg.mpr hxy
  have he : x + h = y := by unfold h; ring
  change u y t ≤ u x t
  rw [← he]
  refine compare_half P.hd P.L.coe_nonneg (translate hu.cont h) hu.cont ?_ ?_ ?_ x t ht
  · intro z
    rw [hu.initial, hu.initial]
    exact hu.data.2.1 (le_add_of_nonneg_right hh)
  · exact fun _ => ⟨1, fun z s hs _ =>
      (sub_le_self _ (hu.range z s hs).1).trans (hu.range (z + h) s hs).2⟩
  intro z s hs hp
  obtain ⟨b, hb, eq⟩ := P.secant (u (z + h) s) (u z s)
  exact ⟨_, _, (hu.equation (z + h) s hs).shift, hu.equation z s hs,
    eq.trans_le (mul_le_mul_of_nonneg_right ((le_abs_self b).trans hb) (sub_nonneg.mpr hp.le))⟩

private def H (P : Law) (u₀ : ℝ → ℝ) (x t : ℝ) := heatSolution u₀ (P.d * t) x

private theorem data_bound (h₀ : IsInvasionData u₀) (x : ℝ) : |u₀ x| ≤ 1 := by
  rw [abs_of_nonneg (h₀.2.2.1 x).1]
  exact (h₀.2.2.1 x).2

/-- For bounded continuous invasion data, `heatSolution_continuous_of_exp_growth` gives
continuity after scaling time by `P.d`. -/
private theorem heat_cont (P : Law) (h₀ : IsInvasionData u₀) : OnHalf (H P u₀) := by
  have hc := heatSolution_continuous_of_exp_growth h₀.1
    (MathlibExt.Analysis.HasExpGrowth.of_bounded ⟨1, data_bound h₀⟩)
  exact (hc.comp (show Continuous (fun p : ℝ × ℝ => (P.d * p.2, p.1)) by fun_prop)).continuousOn

/-- `heatSolution_nonneg` and `abs_heatSolution_le` give the unit interval bound for heat
flow from invasion data, including the extension to nonpositive times. -/
private theorem heat_bound (P : Law) (h₀ : IsInvasionData u₀) (x t : ℝ) :
    H P u₀ x t ∈ Icc (0 : ℝ) 1 :=
  ⟨heatSolution_nonneg (fun z => (h₀.2.2.1 z).1) _ _,
    (le_abs_self _).trans (abs_heatSolution_le h₀.1 (data_bound h₀) _ _)⟩

private theorem heat_eq (P : Law) (h₀ : IsInvasionData u₀) (x : ℝ) (ht : 0 < t) :
    Parabolic (H P u₀) P.d x t 0 := by
  have hb : ∃ M, ∀ x, |u₀ x| ≤ M := ⟨1, data_bound h₀⟩
  have hd := mul_pos P.hd ht
  refine ⟨deriv (deriv (heatSolution u₀ (P.d * t))) x, ?_, ?_⟩
  · exact ⟨deriv (heatSolution u₀ (P.d * t)), Eventually.of_forall fun z =>
      (heatSolution_hasDerivAt_space h₀.1 hb hd z).differentiableAt.hasDerivAt,
      (heatSolution_hasDerivAt_space_two h₀.1 hb hd x).differentiableAt.hasDerivAt⟩
  · rw [add_zero]
    exact heatSolution_hasDerivAt_time_scaled h₀.1 hb P.hd ht x

/-- Time scaling preserves the initial trace by `heatSolution_zero`. -/
private theorem heat_zero (P : Law) (u₀ : ℝ → ℝ) (x : ℝ) : H P u₀ x 0 = u₀ x := by
  simp [H, heatSolution_of_nonpos]

private theorem heat_le (hu : Evolution P u₀ u) (x : ℝ) (ht : 0 ≤ t) :
    H P u₀ x t ≤ u x t := by
  refine compare_half P.hd (le_refl (0 : ℝ)) (heat_cont P hu.data) hu.cont ?_ ?_ ?_ x t ht
  · intro z; rw [heat_zero, hu.initial]
  · exact fun _ => ⟨1, fun z s hs _ =>
      (sub_le_self _ (hu.range z s hs).1).trans (heat_bound P hu.data z s).2⟩
  · intro z s hs _
    exact ⟨_, _, heat_eq P hu.data z hs, hu.equation z s hs, by
      rw [zero_mul]; exact sub_nonpos.mpr (P.nonneg _)⟩

private theorem le_heat (hu : Evolution P u₀ u) (x : ℝ) (ht : 0 ≤ t) :
    u x t ≤ Real.exp (P.r * t) * H P u₀ x t := by
  have hc : OnHalf (fun z s => Real.exp (P.r * s) * H P u₀ z s) :=
    ContinuousOn.mul (by fun_prop) (heat_cont P hu.data)
  refine compare_half P.hd P.hr.le hu.cont hc ?_ ?_ ?_ x t ht
  · intro z; simp [hu.initial, heat_zero]
  · exact fun _ => ⟨1, fun z s hs _ =>
      (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (heat_bound P hu.data z s).1)).trans
        (hu.range z s hs).2⟩
  · intro z s hs _
    exact ⟨_, _, hu.equation z s hs, exponential (heat_eq P hu.data z hs) P.r, by
      linarith only [P.upper _ (hu.range z s hs.le).1]⟩

private theorem heat_diff (hu : Evolution P u₀ u) (x : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    Real.exp (-P.L * t) * (H P u₀ x t - H P u₀ (x + h) t) ≤ u x t - u (x + h) t := by
  have hc := heat_cont P hu.data
  have hs : OnHalf (fun z s => Real.exp (-P.L * s) * (H P u₀ z s - H P u₀ (z + h) s)) :=
    ContinuousOn.mul (by fun_prop) (ContinuousOn.sub hc (translate hc h))
  have hd : OnHalf (fun z s => u z s - u (z + h) s) :=
    ContinuousOn.sub hu.cont (translate hu.cont h)
  have mono (z s : ℝ) (hs : 0 ≤ s) : 0 ≤ u z s - u (z + h) s :=
    sub_nonneg.mpr (hu.antitone hs (le_add_of_nonneg_right hh))
  refine compare_half P.hd (le_refl (0 : ℝ)) hs hd ?_ ?_ ?_ x t ht
  · intro z; simp [hu.initial, heat_zero]
  · refine fun _ => ⟨1, fun z s ht _ => (sub_le_self _ (mono z s ht)).trans ?_⟩
    have hex : Real.exp (-P.L * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.L.coe_nonneg) ht)
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (heat_bound P hu.data _ _).1).trans
      (heat_bound P hu.data z s).2) (Real.exp_pos _).le).trans (by rwa [mul_one])
  intro z s ht he
  have eq := (heat_eq P hu.data z ht).sub ((heat_eq P hu.data (z + h) ht).shift (h := h))
  rw [sub_zero] at eq
  refine ⟨_, _, exponential eq (-P.L), (hu.equation z s ht).sub
    ((hu.equation (z + h) s ht).shift (h := h)), ?_⟩
  obtain ⟨b, hb, eb⟩ := P.secant (u z s) (u (z + h) s)
  rw [zero_mul, sub_nonpos, eb]
  exact (mul_le_mul_of_nonpos_left he.le (neg_nonpos.mpr P.L.coe_nonneg)).trans
    (mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (mono z s ht.le))

/-- At every positive time the solution is strictly positive at every finite point. -/
public theorem positive (hu : Evolution P u₀ u) (x : ℝ) (ht : 0 < t) : 0 < u x t := by
  apply lt_of_lt_of_le _ (hu.heat_le x ht.le)
  have hd := mul_pos P.hd ht
  obtain ⟨y, hy⟩ := (hu.data.2.2.2.1.eventually_const_lt zero_lt_one).exists
  unfold H
  rw [heatSolution_of_pos _ hd]
  have hc : Continuous (heatKernel ℝ (P.d * t)) := continuous_iff_continuousAt.mpr
    fun z => (hasDerivAt_heatKernel_space _ z).continuousAt
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((hc.comp (continuous_const.sub continuous_id)).mul hu.data.1)
    (integrable_heatKernel_mul hu.data.1 ⟨1, data_bound hu.data⟩ hd x)
    (fun z => mul_nonneg (heatKernel_pos hd _).le (hu.data.2.2.1 z).1)
    (x := y) (mul_pos (heatKernel_pos hd _) hy).ne'

/-- At each nonnegative time the solution tends to one on the left. -/
public theorem left (hu : Evolution P u₀ u) (ht : 0 ≤ t) :
    Tendsto (fun x => u x t) atBot (𝓝 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [hu.initial]
    exact hu.data.2.2.2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun x => H P u₀ x t) ?_ (tendsto_const_nhds (x := (1 : ℝ)))
    (fun x => hu.heat_le x ht.le) (fun x => (hu.range x t ht.le).2)
  have hd := mul_pos P.hd ht
  let k := heatKernel ℝ (P.d * t)
  have hc : Continuous k := continuous_iff_continuousAt.mpr
    fun z => (hasDerivAt_heatKernel_space _ z).continuousAt
  have hk (y : ℝ) : 0 ≤ k y := (heatKernel_pos hd _).le
  have eq (x : ℝ) : H P u₀ x t = ∫ y, k y * u₀ (x - y) := by
    unfold H
    rw [heatSolution_of_pos _ hd, ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, k]
  simp_rw [eq]
  have hi : (∫ y, k y) = 1 := integral_heatKernel hd
  rw [← hi]
  refine tendsto_integral_filter_of_dominated_convergence k
    (Eventually.of_forall fun x => (hc.mul (hu.data.1.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => ?_)
    (integrable_heatKernel hd) (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk y)]
    exact mul_le_of_le_one_right (hk y) (data_bound hu.data _)
  · have hh : Tendsto (fun x : ℝ => x - y) atBot atBot := by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-y) tendsto_id
    simpa only [mul_one] using! (hu.data.2.2.2.1.comp hh).const_mul (k y)

private theorem gaussian (P : Law) (h₀ : IsInvasionData u₀) {X : ℝ}
    (hx : ∀ y, X < y → u₀ y = 0) (hh : 0 ≤ h) (x : ℝ) :
    H P u₀ (x + h) 1 ≤ Real.exp (-(h * (x - X)) / (2 * P.d)) * H P u₀ x 1 := by
  have hd := P.hd
  unfold H
  rw [mul_one, heatSolution_of_pos _ hd, heatSolution_of_pos _ hd, ← integral_const_mul]
  have hb : ∃ M, ∀ y, |u₀ y| ≤ M := ⟨1, data_bound h₀⟩
  apply integral_mono (integrable_heatKernel_mul h₀.1 hb hd (x + h))
    ((integrable_heatKernel_mul h₀.1 hb hd x).const_mul _)
  intro y
  by_cases hy : X < y
  · simp [hx y hy]
  dsimp only
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h₀.2.2.1 y).1
  unfold heatKernel
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  nlinarith [mul_nonneg hh (sub_nonneg.mpr (not_lt.mp hy)), sq_nonneg h]

private theorem slope_bound (hu : Evolution P u₀ u) {X : ℝ} (hx : ∀ y, X < y → u₀ y = 0)
    (x : ℝ) : Real.exp (-P.L) * ((x - X) / (2 * P.d)) * H P u₀ x 1 ≤
      -deriv (fun z => u z 1) x := by
  let B := (x - X) / (2 * P.d)
  let G (z : ℝ) := Real.exp (-P.L) * (Real.exp ((z - x) * -B) * H P u₀ x 1)
  have dg : HasDerivAt G (-(Real.exp (-P.L) * B * H P u₀ x 1)) x := by
    convert (((((hasDerivAt_id' x).sub_const x).mul_const (-B)).exp.mul_const
      (H P u₀ x 1)).const_mul (Real.exp (-P.L))) using 1
    simp only [sub_self, zero_mul, Real.exp_zero, one_mul]
    ring
  obtain ⟨_, ⟨g, hg, _⟩, _⟩ := hu.equation x 1 zero_lt_one
  have du := hg.self_of_nhds.differentiableAt.hasDerivAt
  rw [le_neg]
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp du).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp dg).2 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzx : 0 < z - x := sub_pos.mpr hz
  have hi := hu.heat_diff x zero_le_one hzx.le
  have he := gaussian P hu.data hx hzx.le x
  rw [show x + (z - x) = z by ring, mul_one] at hi
  rw [show x + (z - x) = z by ring, show -((z - x) * (x - X)) / (2 * P.d) = (z - x) * -B by
    unfold B; ring] at he
  rw [slope_def_field, slope_def_field]
  apply div_le_div_of_nonneg_right _ hzx.le
  simp only [G, sub_self, zero_mul, Real.exp_zero, one_mul]
  linarith only [hi, mul_le_mul_of_nonneg_left he (Real.exp_pos (-P.L)).le]

/-- At time one, far enough to the right, the negative derivative is at least the
linear decay exponent times the solution. No initial derivative is assumed. -/
public theorem steep (hu : Evolution P u₀ u) :
    ∃ R, ∀ x ≥ R, P.k * u x 1 ≤ -deriv (fun z => u z 1) x := by
  obtain ⟨X, hx⟩ := hu.data.2.2.2.2
  have hd := P.hd
  let B := P.k * Real.exp P.r / Real.exp (-P.L)
  refine ⟨X + B * (2 * P.d), fun x h => ?_⟩
  have he : B ≤ (x - X) / (2 * P.d) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hb := (div_le_iff₀ (Real.exp_pos _)).mp he
  have hl := hu.le_heat x (show (0 : ℝ) ≤ 1 by norm_num)
  rw [mul_one] at hl
  refine le_trans (mul_le_mul_of_nonneg_left hl P.hk.le) (le_trans ?_ (hu.slope_bound hx x))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rwa [mul_comm (Real.exp _)] )
    (heat_bound P hu.data x 1).1

end Evolution

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
