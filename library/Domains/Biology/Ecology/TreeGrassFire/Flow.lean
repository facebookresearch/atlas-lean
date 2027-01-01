/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.TreeGrassFire.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The flow of the tree–grass competition system

The competition system `w' = r_w w (1 - w)`, `g' = r_g g (1 - g - w)` has an explicit flow on the
state square `[0,1]^2`.

## Main definitions

* `Params.tree`, `Params.grass`: the two coordinates of the explicit solution.
* `Params.savannaFlow`: the flow, extended by the identity outside the state square.

## Main results

* `Params.isFlow_savannaFlow`: the explicit solution map is a flow of the competition system in the
  sense of `Params.IsFlow`.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TreeGrassFireWanted

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Params

variable (p : Params)

/-- **Denominator of the logistic solution.** `1 - w + w exp(r_w t)`, for the initial tree biomass
`w`. -/
noncomputable def treeDen (t w : ℝ) : ℝ := 1 - w + w * Real.exp (p.rw * t)

/-- **Tree biomass between fires.** The logistic solution `w exp(r_w t) / (1 - w + w exp(r_w t))` at
time `t`, started at `w`. -/
noncomputable def tree (t w : ℝ) : ℝ := w * Real.exp (p.rw * t) / p.treeDen t w

/-- **Growth factor of rare grass.** `exp(r_g t) (1 - w + w exp(r_w t))^(-r_g/r_w)`, for the initial
tree biomass `w`. -/
noncomputable def grassFactor (t w : ℝ) : ℝ :=
  Real.exp (p.rg * t) * p.treeDen t w ^ (-(p.rg / p.rw))

/-- **Accumulated growth factor.** The integral from `0` to `t` of the growth factor of rare
grass. -/
noncomputable def grassIntegral (t w : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, p.grassFactor s w

/-- **Grass biomass between fires.** The solution `g E(t) / (1 + r_g g ∫_0^t E(s) ds)` at time `t`,
started at the tree biomass `w` and the grass biomass `g`, where `E` is the growth factor of rare
grass. -/
noncomputable def grass (t w g : ℝ) : ℝ :=
  g * p.grassFactor t w / (1 + p.rg * g * p.grassIntegral t w)

open Classical in
/-- **Competition flow.** The explicit solution of the competition system started in the state
square `[0,1]^2`; points outside the square do not move. -/
noncomputable def savannaFlow (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ stateSpace then (p.tree t z.1, p.grass t z.1 z.2) else z

lemma treeDen_pos (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 0 < p.treeDen t w := by
  have h1 := Real.exp_pos (p.rw * t)
  rcases hw.1.eq_or_lt with h | h
  · rw [treeDen, ← h]
    simp
  · have := mul_pos h h1
    have := hw.2
    unfold treeDen
    linarith

lemma tree_zero (w : ℝ) : p.tree 0 w = w := by simp [tree, treeDen]

private lemma grassFactor_zero (w : ℝ) : p.grassFactor 0 w = 1 := by simp [grassFactor, treeDen]

private lemma grassIntegral_zero (w : ℝ) : p.grassIntegral 0 w = 0 := by simp [grassIntegral]

lemma grassFactor_pos (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 0 < p.grassFactor t w :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (p.treeDen_pos t hw) _)

lemma one_sub_tree (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    1 - p.tree t w = (1 - w) / p.treeDen t w := by
  have h := (p.treeDen_pos t hw).ne'
  rw [tree, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, treeDen]
  ring

lemma tree_mem (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : p.tree t w ∈ Icc (0 : ℝ) 1 := by
  have h := p.treeDen_pos t hw
  constructor
  · exact div_nonneg (mul_nonneg hw.1 (Real.exp_pos _).le) h.le
  · have h1 := p.one_sub_tree t hw
    have h2 : 0 ≤ (1 - w) / p.treeDen t w := div_nonneg (by linarith [hw.2]) h.le
    linarith

private lemma treeDen_add (s t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.treeDen (s + t) w = p.treeDen s (p.tree t w) * p.treeDen t w := by
  have h := (p.treeDen_pos t hw).ne'
  have h1 : p.treeDen s (p.tree t w) =
      1 - p.tree t w + p.tree t w * Real.exp (p.rw * s) := rfl
  rw [h1, p.one_sub_tree t hw, tree, add_mul, div_mul_cancel₀ _ h, mul_right_comm,
    div_mul_cancel₀ _ h, treeDen, mul_add, Real.exp_add]
  ring

lemma tree_add (s t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.tree (s + t) w = p.tree s (p.tree t w) := by
  have h := (p.treeDen_pos t hw).ne'
  have h2 := (p.treeDen_pos s (p.tree_mem t hw)).ne'
  have h1 : p.tree s (p.tree t w) =
      p.tree t w * Real.exp (p.rw * s) / p.treeDen s (p.tree t w) := rfl
  rw [h1, tree, p.treeDen_add s t hw, div_eq_div_iff (mul_ne_zero h2 h) h2, tree, mul_add,
    Real.exp_add]
  field_simp

lemma grassFactor_add (s t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.grassFactor (s + t) w = p.grassFactor s (p.tree t w) * p.grassFactor t w := by
  rw [grassFactor, p.treeDen_add s t hw, Real.mul_rpow (p.treeDen_pos s (p.tree_mem t hw)).le
    (p.treeDen_pos t hw).le, mul_add, Real.exp_add, grassFactor, grassFactor]
  ring

private lemma continuous_treeDen (w : ℝ) : Continuous fun t => p.treeDen t w := by
  unfold treeDen
  fun_prop

private lemma continuous_grassFactor {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    Continuous fun t => p.grassFactor t w := by
  unfold grassFactor
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((p.continuous_treeDen w).rpow_const fun t => Or.inl (p.treeDen_pos t hw).ne')

lemma grassIntegral_add (s t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.grassIntegral (s + t) w =
      p.grassIntegral t w + p.grassFactor t w * p.grassIntegral s (p.tree t w) := by
  have hint : ∀ a b, IntervalIntegrable (fun s => p.grassFactor s w) volume a b := fun a b =>
    (p.continuous_grassFactor hw).intervalIntegrable a b
  have h1 : p.grassFactor t w * p.grassIntegral s (p.tree t w) =
      ∫ x in (0 : ℝ)..s, p.grassFactor (x + t) w := by
    rw [grassIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [p.grassFactor_add x t hw]
    ring
  rw [h1, intervalIntegral.integral_comp_add_right (fun x => p.grassFactor x w) t, zero_add,
    grassIntegral, grassIntegral, intervalIntegral.integral_add_adjacent_intervals (hint _ _)
      (hint _ _)]

private lemma grassIntegral_nonneg {t : ℝ} (ht : 0 ≤ t) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 ≤ p.grassIntegral t w :=
  intervalIntegral.integral_nonneg ht fun s _ => (p.grassFactor_pos s hw).le

private lemma hasDerivAt_grassIntegral (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => p.grassIntegral t w) (p.grassFactor t w) t :=
  ((p.continuous_grassFactor hw).integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
  have h := ((hasDerivAt_id t).const_mul c).exp
  simpa [mul_comm] using h

private lemma hasDerivAt_treeDen (t w : ℝ) :
    HasDerivAt (fun t => p.treeDen t w) (w * (p.rw * Real.exp (p.rw * t))) t :=
  ((hasDerivAt_exp_mul p.rw t).const_mul w).const_add (1 - w)

private lemma hasDerivAt_tree (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => p.tree t w) (p.rw * p.tree t w * (1 - p.tree t w)) t := by
  have h := (p.treeDen_pos t hw).ne'
  have h1 : HasDerivAt (fun t => p.tree t w) _ t :=
    ((hasDerivAt_exp_mul p.rw t).const_mul w).div (p.hasDerivAt_treeDen t w) h
  refine h1.congr_deriv ?_
  rw [p.one_sub_tree t hw, tree]
  field_simp
  rw [treeDen]
  ring

private lemma hasDerivAt_grassFactor (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => p.grassFactor t w) (p.rg * (1 - p.tree t w) * p.grassFactor t w) t := by
  have h := p.treeDen_pos t hw
  have h0 := p.rw_pos.ne'
  have h1 : HasDerivAt (fun t => p.grassFactor t w) _ t := (hasDerivAt_exp_mul p.rg t).mul
    ((p.hasDerivAt_treeDen t w).rpow_const (p := -(p.rg / p.rw)) (Or.inl h.ne'))
  refine h1.congr_deriv ?_
  rw [Real.rpow_sub_one h.ne', grassFactor, tree]
  field_simp
  ring

lemma grassDen_pos {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hg : 0 ≤ g) :
    0 < 1 + p.rg * g * p.grassIntegral t w := by
  have := mul_nonneg (mul_nonneg p.rg_pos.le hg) (p.grassIntegral_nonneg ht hw)
  linarith

private lemma hasDerivAt_grass {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hg : 0 ≤ g) : HasDerivAt (fun t => p.grass t w g)
      (p.rg * p.grass t w g * (1 - p.grass t w g - p.tree t w)) t := by
  have h := (p.grassDen_pos ht hw hg).ne'
  have h1 : HasDerivAt (fun t => p.grass t w g) _ t :=
    ((p.hasDerivAt_grassFactor t hw).const_mul g).div
      (((p.hasDerivAt_grassIntegral t hw).const_mul (p.rg * g)).const_add 1) h
  have h2 : p.grass t w g * (1 + p.rg * g * p.grassIntegral t w) = g * p.grassFactor t w :=
    div_mul_cancel₀ _ h
  refine h1.congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 h)]
  linear_combination (-(p.rg * (1 - p.tree t w) * (1 + p.rg * g * p.grassIntegral t w)) +
    p.rg * (p.grass t w g * (1 + p.rg * g * p.grassIntegral t w) + g * p.grassFactor t w)) * h2

private lemma grassFactor_le {t : ℝ} (ht : 0 ≤ t) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.grassFactor t w ≤ 1 + p.rg * p.grassIntegral t w := by
  have h1 : ∀ t, HasDerivAt (fun t => 1 + p.rg * p.grassIntegral t w - p.grassFactor t w)
      (p.rg * p.grassFactor t w - p.rg * (1 - p.tree t w) * p.grassFactor t w) t := fun t =>
    (((p.hasDerivAt_grassIntegral t hw).const_mul p.rg).const_add 1).sub
      (p.hasDerivAt_grassFactor t hw)
  have h2 : Monotone fun t => 1 + p.rg * p.grassIntegral t w - p.grassFactor t w := by
    refine monotone_of_hasDerivAt_nonneg h1 fun t => ?_
    have h3 := mul_nonneg (mul_nonneg p.rg_pos.le (p.tree_mem t hw).1) (p.grassFactor_pos t hw).le
    simp only [Pi.zero_apply]
    linarith
  have h3 := h2 ht
  simp only [grassIntegral_zero, grassFactor_zero] at h3
  linarith

private lemma grass_nonneg {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hg : 0 ≤ g) :
    0 ≤ p.grass t w g :=
  div_nonneg (mul_nonneg hg (p.grassFactor_pos t hw).le) (p.grassDen_pos ht hw hg).le

lemma grass_pos {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hg : 0 < g) :
    0 < p.grass t w g :=
  div_pos (mul_pos hg (p.grassFactor_pos t hw)) (p.grassDen_pos ht hw hg.le)

lemma grass_mem {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    p.grass t w g ∈ Icc (0 : ℝ) 1 := by
  refine ⟨p.grass_nonneg ht hw hg.1, ?_⟩
  rw [grass, div_le_one (p.grassDen_pos ht hw hg.1)]
  have h1 := mul_le_mul_of_nonneg_left (p.grassFactor_le ht hw) hg.1
  have h2 := hg.2
  linarith

private lemma grass_zero (w g : ℝ) : p.grass 0 w g = g := by
  simp [grass, grassFactor_zero, grassIntegral_zero]

private lemma grass_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hg : 0 ≤ g) : p.grass (s + t) w g = p.grass s (p.tree t w) (p.grass t w g) := by
  have h1 := (p.grassDen_pos (add_nonneg hs ht) hw hg).ne'
  have h2 := (p.grassDen_pos ht hw hg).ne'
  have h3 := (p.grassDen_pos hs (p.tree_mem t hw) (p.grass_nonneg ht hw hg)).ne'
  have h4 : p.grass s (p.tree t w) (p.grass t w g) = p.grass t w g * p.grassFactor s (p.tree t w) /
      (1 + p.rg * p.grass t w g * p.grassIntegral s (p.tree t w)) := rfl
  have h5 : p.grass t w g * (1 + p.rg * g * p.grassIntegral t w) = g * p.grassFactor t w :=
    div_mul_cancel₀ _ h2
  rw [h4, grass, div_eq_div_iff h1 h3, p.grassIntegral_add s t hw, p.grassFactor_add s t hw]
  linear_combination (-p.grassFactor s (p.tree t w)) * h5

lemma savannaFlow_of_mem (t : ℝ) {z : ℝ × ℝ} (hz : z ∈ stateSpace) :
    p.savannaFlow t z = (p.tree t z.1, p.grass t z.1 z.2) := by
  rw [savannaFlow, ite_eq_left hz]

lemma savannaFlow_of_notMem (t : ℝ) {z : ℝ × ℝ} (hz : z ∉ stateSpace) :
    p.savannaFlow t z = z := by
  rw [savannaFlow, ite_eq_right hz]

lemma savannaFlow_mem {t : ℝ} (ht : 0 ≤ t) {z : ℝ × ℝ} (hz : z ∈ stateSpace) :
    p.savannaFlow t z ∈ stateSpace := by
  rw [p.savannaFlow_of_mem t hz]
  exact ⟨p.tree_mem t hz.1, p.grass_mem ht hz.1 hz.2⟩

lemma savannaFlow_zero (z : ℝ × ℝ) : p.savannaFlow 0 z = z := by
  by_cases hz : z ∈ stateSpace
  · rw [p.savannaFlow_of_mem 0 hz, tree_zero, grass_zero]
  · exact p.savannaFlow_of_notMem 0 hz

lemma savannaFlow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℝ × ℝ) :
    p.savannaFlow (s + t) z = p.savannaFlow s (p.savannaFlow t z) := by
  by_cases hz : z ∈ stateSpace
  · rw [p.savannaFlow_of_mem s (p.savannaFlow_mem ht hz), p.savannaFlow_of_mem t hz,
      p.savannaFlow_of_mem _ hz, p.tree_add s t hz.1, p.grass_add hs ht hz.1 hz.2.1]
  · rw [p.savannaFlow_of_notMem _ hz, p.savannaFlow_of_notMem t hz, p.savannaFlow_of_notMem s hz]

/-- **The explicit solution is a flow of the competition system.** It is the identity at time zero
and additive in nonnegative times, solves the competition system at every time `t ≥ 0` from every
point of the state square, and maps the state square to itself at nonnegative times. -/
theorem isFlow_savannaFlow : p.IsFlow p.savannaFlow := by
  refine ⟨p.savannaFlow_zero, fun s t hs ht z => p.savannaFlow_add hs ht z, fun z hz t ht => ?_,
    fun s hs z hz => p.savannaFlow_mem hs hz⟩
  have h1 : (fun t => p.savannaFlow t z) = fun t => (p.tree t z.1, p.grass t z.1 z.2) :=
    funext fun t => p.savannaFlow_of_mem t hz
  simp only [h1]
  rw [p.savannaFlow_of_mem t hz]
  exact HasDerivAt.prodMk (p.hasDerivAt_tree t hz.1) (p.hasDerivAt_grass ht hz.1 hz.2.1)

end Params

end WantedExt.Biology.Ecology.TreeGrassFireWanted
