/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.Control
public import MathlibExt.Analysis.HyperbolicMotions.PlanarAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A finite-action path

Let `L` be a finite family of continuous linear maps between finite-dimensional real
inner product spaces admitting a common planar displacement `Shift L`. For any initial
point and velocity there is a square-integrable control whose path has finite potential
integral on every interval `(0,b]`, even from an initial collision.
-/

noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An extended-real potential, infinite at every collision. -/
@[expose] public def potential (L : ι → F →L[ℝ] E) (x : F) : ℝ≥0∞ := ∑ i, (‖L i x‖ₑ)⁻¹

variable (L : ι → F →L[ℝ] E)

/-- For any finite family `L` of continuous linear maps between real inner product spaces, the
sum of reciprocal separation norms is continuous with values in `ℝ≥0∞`, including at collisions.
-/
@[fun_prop] public lemma continuous_potential : Continuous (potential L) := by
  unfold potential
  fun_prop

/-- A simultaneous linear displacement `B` such that `L i (B y) = coef i • A y` for a
common isometric embedding `A` of the plane, with `1 ≤ |coef i|` for every index. -/
public structure Shift (L : ι → F →L[ℝ] E) where
  A : ℂ →ₗᵢ[ℝ] E
  B : ℂ →L[ℝ] F
  coef : ι → ℝ
  bound : ∀ i, 1 ≤ |coef i|
  proj : ∀ i y, L i (B y) = coef i • A y

variable [FiniteDimensional ℝ E]

/-- For a finite family of continuous linear maps `L` from a real inner product space to a
finite-dimensional real inner product space, suppose `P : Shift L` and `d > 0`. For any `z` and
real `s`, averaging the potential at `z + s • P.B y` under `planeLaw d` gives at most the sum of
the reciprocals of `max ‖L i z‖ (|s| * d)`, with the reciprocal of zero interpreted as infinity.
-/
public lemma mean_bound (P : Shift L) {d : ℝ} (hd : 0 < d) (z : F) (s : ℝ) :
    ∫⁻ y, potential L (z + s • P.B y) ∂planeLaw d ≤
      ∑ i, (ENNReal.ofReal (max ‖L i z‖ (|s| * d)))⁻¹ := by
  unfold potential
  rw [lintegral_finsetSum _ (fun i _ ↦ Continuous.measurable (by fun_prop))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [map_add, map_smul, P.proj, smul_smul]
  refine (average_reciprocal hd P.A (L i z) (s * P.coef i)).trans ?_
  rw [abs_mul]
  refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  exact le_mul_of_one_le_right (abs_nonneg _) (P.bound i)

private def spread (t : ℝ) : ℝ := (min t 1) ^ ((2 : ℝ) / 3)

variable [FiniteDimensional ℝ F]

private lemma spread_control (e : F) :
    ∃ u : Control F, ∀ t : ℝ, 0 ≤ t → prim u t = spread t • e := by
  let f (s : ℝ) := ((2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3)) • e
  let g := (Ioc 0 1).indicator f
  have hg : MemLp g 2 volume := by
    have hm : AEStronglyMeasurable g volume := by
      unfold g f
      apply AEStronglyMeasurable.indicator _ measurableSet_Ioc
      exact (Measurable.aestronglyMeasurable (by fun_prop)).smul aestronglyMeasurable_const
    rw [memLp_two_iff_integrable_sq_norm hm]
    have he : (fun s ↦ ‖g s‖ ^ 2) = (Ioc 0 1).indicator (fun s ↦ ‖f s‖ ^ 2) := by
      ext s
      by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;> simp [g, hs]
    rw [he, integrable_indicator_iff measurableSet_Ioc]
    have hi : IntegrableOn (fun s : ℝ ↦ s ^ (-(2 : ℝ) / 3)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(2 : ℝ) / 3)).1
    refine ((hi.const_mul ((2 / 3 : ℝ) ^ 2)).mul_const (‖e‖ ^ 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold f
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      ← Real.rpow_mul_natCast (le_of_lt hs.1)]
    norm_num
  refine ⟨hg.toLp g, fun t ht ↦ ?_⟩
  have hm : 0 ≤ min t 1 := le_min ht zero_le_one
  rw [prim, intervalIntegral.integral_of_le ht,
    integral_congr_ae (ae_restrict_of_ae hg.coeFn_toLp)]
  unfold g
  rw [setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, ← intervalIntegral.integral_of_le hm]
  unfold f spread
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : -1 < -(1 : ℝ) / 3)),
    show -(1 : ℝ) / 3 + 1 = 2 / 3 by norm_num, Real.zero_rpow (by norm_num)]
  congr 1
  ring

private lemma spread_integrable (b : ℝ) :
    ∫⁻ t in Ioc 0 b, (ENNReal.ofReal (|spread t| * 1))⁻¹ < ∞ := by
  have hi : IntegrableOn (fun s : ℝ ↦ s ^ (-(2 : ℝ) / 3)) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(2 : ℝ) / 3)).1
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (Integrable.lintegral_lt_top
    (hi.add (integrableOn_const (C := (1 : ℝ)) (measure_Ioc_lt_top.ne))))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : 0 < t := ht.1
  have hs : 0 < spread t := by unfold spread; positivity
  rw [mul_one, abs_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs]
  apply ENNReal.ofReal_le_ofReal
  change (spread t)⁻¹ ≤ t ^ (-(2 : ℝ) / 3) + 1
  unfold spread
  rw [neg_div, Real.rpow_neg ht'.le]
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h, Real.one_rpow, inv_one]
    exact le_add_of_nonneg_left (by positivity)

/-- For a finite family of continuous linear maps `L` between finite-dimensional real inner
product spaces with a `Shift L`, and any position `x` and velocity `v`, there is a control `u`
for which the integral of `potential L` along `path x v u` over `(0,b]` is finite for every real
`b`. -/
public theorem exists_competitor (P : Shift L) (x v : F) :
    ∃ u : Control F, ∀ b : ℝ, ∫⁻ t in Ioc 0 b, potential L (path x v u t) < ∞ := by
  have := planeLaw_prob one_pos
  let f (y : ℂ) (t : ℝ) := potential L (x + t • v + spread t • P.B y)
  have hf : Measurable (Function.uncurry f) := by
    apply Continuous.measurable
    unfold f Function.uncurry spread
    fun_prop (disch := norm_num)
  have good (n : ℕ) : ∀ᵐ y ∂planeLaw 1, ∫⁻ t in Ioc (0 : ℝ) n, f y t < ∞ := by
    apply ae_lt_top hf.lintegral_prod_right
    rw [lintegral_lintegral_swap hf.aemeasurable]
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) n, ∑ _i : ι, (ENNReal.ofReal (|spread t| * 1))⁻¹ := by
        refine lintegral_mono fun t ↦ (mean_bound L P one_pos (x + t • v) (spread t)).trans ?_
        exact Finset.sum_le_sum fun i _ ↦ ENNReal.inv_le_inv.mpr
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      _ < ∞ := by
        rw [lintegral_finsetSum _ (fun i _ ↦ by unfold spread; fun_prop)]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ spread_integrable _
  obtain ⟨y, hy⟩ := (ae_all_iff.mpr good).exists
  obtain ⟨u, hu⟩ := spread_control (P.B y)
  refine ⟨u, fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine lt_of_le_of_lt ?_ (hy n)
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc_right hn))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [path, hu t (le_of_lt ht.1), f]

end HyperbolicMotions
