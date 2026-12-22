/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unit-ball images under complex Volterra integration

Primitives of the unit ball have a common Lipschitz constant. Their uniform limits need not be
primitives of continuous functions: smooth regularizations of a corner give an explicit example.
-/

public section

open Filter Set Metric Topology MeasureTheory intervalIntegral Real
open scoped BoundedContinuousFunction

namespace ContinuousMap

local notation "I" => Set.Icc (0 : ℝ) 1
local notation "VSpace" => I →ᵇ ℂ

private noncomputable def extI (f : VSpace) (t : ℝ) := f (projIcc 0 1 zero_le_one t)

private theorem cont_extI (f : VSpace) : Continuous (extI f) :=
  f.continuous.comp continuous_projIcc

private noncomputable def prim (f : VSpace) : VSpace :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ t in 0..(x : ℝ), extI f t,
    (continuous_primitive (fun a b => (cont_extI f).intervalIntegrable a b) 0).comp
      continuous_subtype_val⟩

private theorem prim_dist (f : VSpace) (x y : I) : dist (prim f x) (prim f y) ≤ ‖f‖ * dist x y := by
  rw [dist_eq_norm]
  change ‖(∫ t in 0..(x : ℝ), extI f t) - ∫ t in 0..(y : ℝ), extI f t‖ ≤ _
  rw [integral_interval_sub_left ((cont_extI f).intervalIntegrable _ _)
    ((cont_extI f).intervalIntegrable _ _)]
  exact norm_integral_le_of_norm_le_const fun t _ => f.norm_coe_le_norm _

private theorem prim_bound (f : VSpace) : ‖prim f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  change ‖∫ t in 0..(x : ℝ), extI f t‖ ≤ _
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := (x : ℝ))
    (f := extI f) (C := ‖f‖) fun _ _ => f.norm_coe_le_norm _
  simpa only [sub_zero, abs_of_nonneg x.2.1] using
    h.trans (mul_le_of_le_one_right (norm_nonneg f) (by simpa [abs_of_nonneg x.2.1] using x.2.2))

/-- **Complex Volterra integration on the unit interval.**
The bounded complex-linear operator $V$ on $C([0,1],\mathbb C)$ with its supremum norm sends
$f$ to its primitive $x\mapsto\int_0^x f(t)\,dt$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.4, p. 177. Lebl specifies this integral operator in the problem; its packaging as a
bounded complex-linear map is derived here. -/
noncomputable def complexVolterra : VSpace →L[ℂ] VSpace :=
  LinearMap.mkContinuous (𝕜 := ℂ) (⟨⟨prim, by
    intro f g
    ext x
    exact integral_add ((cont_extI f).intervalIntegrable _ _) ((cont_extI g).intervalIntegrable _ _)
    ⟩, by
    intro c f
    ext x
    exact integral_smul c (extI f)⟩ : VSpace →ₗ[ℂ] VSpace) 1 (by simpa using prim_bound)

/-- **Evaluation of the complex Volterra operator.**
For $f\in C([0,1],\mathbb C)$ and $x\in[0,1]$, $(Vf)(x)$ is the integral from zero to $x$ of
$t\mapsto f(\max(0,\min(t,1)))$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.4, p. 177. The integral formula on the unit interval is given in the exercise; the
clamped real-line representative is derived here. -/
theorem complexVolterra_apply (f : VSpace) (x : I) :
    complexVolterra f x = ∫ t in 0..(x : ℝ), f (projIcc 0 1 zero_le_one t) := by
  unfold complexVolterra prim extI
  rfl

/-- **Lipschitz estimate for a complex Volterra primitive.**
For $f\in C([0,1],\mathbb C)$ and $x,y\in[0,1]$,
$|(Vf)(x)-(Vf)(y)|\le\|f\|_\infty|x-y|$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.4(a), p. 177; this
quantitative equicontinuity estimate is derived here. -/
theorem dist_complexVolterra_le (f : VSpace) (x y : I) :
    dist (complexVolterra f x) (complexVolterra f y) ≤ ‖f‖ * dist x y := prim_dist f x y

private theorem compact_ball : IsCompact (closure (complexVolterra '' closedBall 0 1)) := by
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
  · rintro _ x ⟨f, hf, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hf ⊢
    exact ((prim f).norm_coe_le_norm _).trans ((prim_bound f).trans hf)
  · apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun x y hxy g => ?_⟩
    obtain ⟨f, hf, he⟩ := g.2
    rw [← he]
    rw [mem_closedBall, dist_zero_right] at hf
    exact ((dist_complexVolterra_le f x y).trans
      (mul_le_of_le_one_left dist_nonneg hf)).trans_lt hxy

private noncomputable def corner : VSpace := BoundedContinuousFunction.mkOfCompact
  ⟨fun x => ((|(x : ℝ) - 1/2| - 1/2 : ℝ) : ℂ), by fun_prop⟩

private noncomputable def smooth (h u : ℝ) := √(u^2 + h^2)

private theorem smooth_error {h : ℝ} (hh : 0 < h) (u : ℝ) :
    |u| ≤ smooth h u ∧ smooth h u ≤ |u| + h := by
  have h1 := sqrt_le_sqrt (show u^2 ≤ u^2 + h^2 from le_add_of_nonneg_right (sq_nonneg h))
  rw [sqrt_sq_eq_abs] at h1
  have h2 : u^2 + h^2 ≤ (|u| + h)^2 := by
    nlinarith [sq_abs u, mul_nonneg (abs_nonneg u) hh.le]
  have h3 := sqrt_le_sqrt h2
  rw [sqrt_sq (by positivity : 0 ≤ |u| + h)] at h3
  exact ⟨h1, h3⟩

private theorem smooth_pos {h : ℝ} (hh : 0 < h) (u : ℝ) : 0 < smooth h u := by
  unfold smooth
  positivity

private theorem cont_slope {h : ℝ} (hh : 0 < h) :
    Continuous (fun x : ℝ => (x - 1/2) / smooth h (x - 1/2)) := by
  apply Continuous.div (by fun_prop) (by unfold smooth; fun_prop)
  exact fun x => (smooth_pos hh _).ne'

private noncomputable def slopeInput {h : ℝ} (hh : 0 < h) : VSpace :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x =>
    ((((x : ℝ) - 1/2) / smooth h (x - 1/2) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((cont_slope hh).comp continuous_subtype_val)⟩

private theorem slopeInput_mem {h : ℝ} (hh : 0 < h) : slopeInput hh ∈ closedBall 0 1 := by
  rw [mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  change ‖((((x : ℝ) - 1/2) / smooth h (x - 1/2) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (smooth_pos hh _)]
  exact (div_le_one (smooth_pos hh _)).mpr (smooth_error hh _).1

private theorem slopeInput_primitive {h : ℝ} (hh : 0 < h) (x : I) :
    complexVolterra (slopeInput hh) x =
      ((smooth h ((x : ℝ) - 1/2) - smooth h (0 - 1/2) : ℝ) : ℂ) := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => smooth h (t - 1/2))
      ((y - 1/2) / smooth h (y - 1/2)) y := by
    have H := ((((hasDerivAt_id y).sub_const (1/2)).pow 2).add_const (h^2)).sqrt
      (by dsimp; positivity)
    convert H using 1
    · rfl
    · change (y - 1/2) / smooth h (y - 1/2) =
        2 * (y - 1/2) ^ (2 - 1 : ℕ) * 1 / (2 * smooth h (y - 1/2))
      ring
  change (∫ t in 0..(x : ℝ), extI (slopeInput hh) t) = _
  calc
    _ = ∫ t in 0..(x : ℝ), (((t - 1/2) / smooth h (t - 1/2) : ℝ) : ℂ) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le x.2.1] at ht
      simp only [extI, projIcc_of_mem zero_le_one (show t ∈ I from ⟨ht.1, ht.2.trans x.2.2⟩)]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_ofReal,
        integral_eq_sub_of_hasDerivAt (fun y _ => hd y) ((cont_slope hh).intervalIntegrable _ _)]

private theorem corner_in_closure : corner ∈ closure (complexVolterra '' closedBall 0 1) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let h := ε / 2
  have hh : 0 < h := half_pos hε
  refine ⟨_, ⟨slopeInput hh, slopeInput_mem hh, rfl⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le hh.le).mpr
  intro x
  rw [slopeInput_primitive hh]
  change dist (((|(x : ℝ) - 1/2| - 1/2 : ℝ) : ℂ)) _ ≤ h
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hx := smooth_error hh ((x : ℝ) - 1/2)
  have hz := smooth_error hh (0 - 1/2)
  norm_num only [zero_sub, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hz
  constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]

private theorem corner_not_in_range : corner ∉ range complexVolterra := by
  rintro ⟨f, hf⟩
  let P (t : ℝ) := ∫ u in 0..t, extI f u
  have hc := cont_extI f
  have hd : DifferentiableAt ℝ P (1/2) :=
    (integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).differentiableAt
  have hshift : DifferentiableAt ℝ (fun t : ℝ => t + 1/2) 0 := by fun_prop
  have hP : DifferentiableAt ℝ (fun t : ℝ => P (t + 1/2)) 0 := by
    exact DifferentiableAt.comp (g := P) (f := fun t : ℝ => t + 1/2) 0 (by simpa using hd) hshift
  have h0 : DifferentiableAt ℝ (fun t : ℝ => (P (t + 1/2)).re + 1/2) 0 :=
    (Complex.reCLM.differentiableAt.comp 0 hP).add_const _
  apply not_differentiableAt_abs_zero (h0.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1/2)]
    with t ht
  have htI : t + 1/2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he := DFunLike.congr_fun hf (⟨t + 1/2, htI⟩ : I)
  change P (t + 1/2) = ((|t + 1/2 - 1/2| - 1/2 : ℝ) : ℂ) at he
  change |t| = (P (t + 1/2)).re + 1/2
  rw [he]
  simp

/-- **The Volterra operator is compact but its closed unit ball image is not closed.**
For complex continuous functions on $[0,1]$ with the supremum norm, the indefinite-integration
operator $V$ is compact: the image of the open unit ball has compact closure. The image of the
closed unit ball under $V$ is not closed.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.4(a,b), p. 177. -/
theorem complexVolterra_compact_not_closed_ball : IsCompactOperator complexVolterra ∧
    IsCompact (closure (complexVolterra '' ball 0 1)) ∧
    ¬ IsClosed (complexVolterra '' closedBall 0 1) := by
  have h := (isCompactOperator_iff_isCompact_closure_image_closedBall
    complexVolterra.toLinearMap zero_lt_one).mpr compact_ball
  refine ⟨h, (isCompactOperator_iff_isCompact_closure_image_ball
    complexVolterra.toLinearMap zero_lt_one).mp h, fun hclosed => ?_⟩
  have hc := corner_in_closure
  rw [hclosed.closure_eq] at hc
  exact corner_not_in_range (image_subset_range _ _ hc)

end ContinuousMap
