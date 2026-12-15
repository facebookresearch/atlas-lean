/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.Straszewicz
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import MathlibExt.MeasureTheory.Integral.ExpNegHomogeneous
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Compact

/-!
# The Santaló point of a convex body

For a convex body `K` (a compact convex set with nonempty interior) in a finite-dimensional real
inner product space `E`, and `z` in the interior of `K`, the polar body of `K` with respect to `z`
is `(K - z)° = {y : ⟪x - z, y⟫ ≤ 1 for all x ∈ K}`. Its volume `Φ_K (z)` is a strictly convex
function of `z` on the interior of `K` that tends to `+∞` at the boundary, so it has a unique
minimum point, the Santaló point of `K`.

## Main definitions

* `MathlibExt.Geometry.Convex.santaloFunction K z`: the volume `Φ_K (z)` of the polar of `K - z`.
* `MathlibExt.Geometry.Convex.IsSantaloPoint K s`: `s` minimizes `Φ_K` over the interior of `K`.

## Main results

* `MathlibExt.Geometry.Convex.strictConvexOn_santaloFunction`: `Φ_K` is strictly convex on the
  interior of `K`.
* `MathlibExt.Geometry.Convex.tendsto_santaloFunction_atTop`: `Φ_K (z) → +∞` as `z` tends to a
  boundary point of `K` through the interior.
* `MathlibExt.Geometry.Convex.existsUnique_isSantaloPoint`: `K` has exactly one Santaló point.
* `MathlibExt.Geometry.Convex.isSantaloPoint_zero_of_neg_eq`: for `K = -K` it is the origin.

## Method

With the support function `h_K = suppFunc K (innerSL ℝ ·)` of
`MathlibExt.Analysis.Convex.Straszewicz.suppFunc`, the polar `(K - z)°` is the sublevel set
`{h_K - ⟪z, ·⟫ ≤ 1}` of a positively homogeneous gauge, so
`n! * Φ_K (z) = ∫ exp (⟪z, y⟫ - h_K y) dy`
(`MathlibExt.MeasureTheory.lintegral_exp_neg_of_homogeneous`). For `z ≠ z'` the integrand is
strictly convex along `[z, z']` for every `y` off the hyperplane `⟪z - z', y⟫ = 0`, which gives the
strict convexity. Fatou's lemma makes the integral lower semicontinuous in `z`, and it is infinite
at a boundary point, where the polar contains infinitely many disjoint balls of a fixed radius. A
lower semicontinuous function attains its minimum on the compact set `K`; the infinite boundary
values put the minimum in the interior.

The smoothness of `Φ_K` and the characterization of the Santaló point by the barycenter of the
polar are not proved here; they are stated in `WantedExt.Geometry.SantaloPointWanted`.

## References

* [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (Proposition 1, pp. 3–4; arXiv
  version 1)][meyer1998santalo] states the integral formula for the volume of the polar, the strict
  convexity of the volume of the polar with respect to a point, and that it has a unique minimum
  at the Santaló point (page 1, and the proof of Proposition 1 on page 4).
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory* (§10.5, Theorem 10.5.7,
  pp. 545–547)][schneider2014convex] is the source the graph page cites for the whole statement;
  it was not read here.
-/

@[expose] public section

open MeasureTheory Set Metric Module
open MetaMathlibExt (polarSet)
open MathlibExt.MeasureTheory
open MathlibExt.Analysis.Convex.Straszewicz (suppFunc suppFunc_continuous)
open scoped ENNReal Pointwise

namespace MathlibExt.Geometry.Convex

section Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

-- Every point of a compact set is below its support function, in the direction `y`.
private theorem inner_le_suppFunc (hK : IsCompact K) {x : E} (hx : x ∈ K) (y : E) :
    inner ℝ x y ≤ suppFunc K (innerSL ℝ y) := by
  have h := le_csSup ((hK.image (innerSL ℝ y).continuous).bddAbove) ⟨x, hx, rfl⟩
  rw [innerSL_apply_apply, real_inner_comm] at h
  exact h

-- The support function of a nonempty set is the least upper bound of the inner products.
private theorem suppFunc_le_of_inner_le (hne : K.Nonempty) {y : E} {c : ℝ}
    (h : ∀ x ∈ K, inner ℝ x y ≤ c) : suppFunc K (innerSL ℝ y) ≤ c :=
  csSup_le (hne.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    change (innerSL ℝ y) x ≤ c
    rw [innerSL_apply_apply, real_inner_comm]
    exact h x hx)

-- The support function is positively homogeneous.
private theorem suppFunc_innerSL_smul (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ} (ht : 0 < t)
    (y : E) : suppFunc K (innerSL ℝ (t • y)) = t * suppFunc K (innerSL ℝ y) := by
  apply le_antisymm
  · refine suppFunc_le_of_inner_le hne fun x hx => ?_
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_suppFunc hK hx y) ht.le
  · have h := suppFunc_le_of_inner_le hne (y := y) (c := t⁻¹ * suppFunc K (innerSL ℝ (t • y)))
      fun x hx => by
        have := inner_le_suppFunc hK hx (t • y)
        rw [real_inner_smul_right] at this
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
        exact this
    calc t * suppFunc K (innerSL ℝ y)
        ≤ t * (t⁻¹ * suppFunc K (innerSL ℝ (t • y))) := mul_le_mul_of_nonneg_left h ht.le
      _ = suppFunc K (innerSL ℝ (t • y)) := by field_simp

-- The support function is subadditive.
private theorem suppFunc_innerSL_add_le (hK : IsCompact K) (hne : K.Nonempty) (y₁ y₂ : E) :
    suppFunc K (innerSL ℝ (y₁ + y₂)) ≤
      suppFunc K (innerSL ℝ y₁) + suppFunc K (innerSL ℝ y₂) := by
  refine suppFunc_le_of_inner_le hne fun x hx => ?_
  rw [inner_add_right]
  exact add_le_add (inner_le_suppFunc hK hx y₁) (inner_le_suppFunc hK hx y₂)

-- The support function of a compact set is continuous in the direction.
private theorem continuous_suppFunc_innerSL (hK : IsCompact K) :
    Continuous fun y : E => suppFunc K (innerSL ℝ y) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [suppFunc, Set.image_empty, Real.sSup_empty]
    exact continuous_const
  · exact (suppFunc_continuous hK hne).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous

-- The support function at the origin is zero.
private theorem suppFunc_innerSL_zero (hK : IsCompact K) (hne : K.Nonempty) :
    suppFunc K (innerSL ℝ (0 : E)) = 0 := by
  have h := suppFunc_innerSL_smul hK hne (t := 2) two_pos (0 : E)
  rw [smul_zero] at h
  linarith

-- A set inside the closed ball of radius `R` has support function at most `R * ‖y‖`.
private theorem suppFunc_innerSL_le_mul_norm (hne : K.Nonempty) {R : ℝ}
    (hR : K ⊆ closedBall 0 R) (y : E) : suppFunc K (innerSL ℝ y) ≤ R * ‖y‖ :=
  suppFunc_le_of_inner_le hne fun x hx => by
    have hx' : ‖x‖ ≤ R := by simpa using hR hx
    calc inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * ‖y‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg y)

-- A set that contains the closed ball of radius `r` about `z` has `h_K y - ⟪z, y⟫ ≥ r * ‖y‖`.
private theorem mul_norm_le_suppFunc_innerSL_sub (hK : IsCompact K) {z : E} {r : ℝ}
    (hr : 0 ≤ r) (hball : closedBall z r ⊆ K) (y : E) :
    r * ‖y‖ ≤ suppFunc K (innerSL ℝ y) - inner ℝ z y := by
  by_cases hy : y = 0
  · subst hy
    simp only [norm_zero, mul_zero, inner_zero_right, sub_zero]
    rw [suppFunc_innerSL_zero hK ⟨z, hball (mem_closedBall_self hr)⟩]
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hmem : z + (r / ‖y‖) • y ∈ closedBall z r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      field_simp
      exact le_rfl
    have := inner_le_suppFunc hK (hball hmem) y
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have e : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp
    linarith

/-- **The polar of a translate through the support function.** For a nonempty compact set `K` in
a real inner product space and points `z` and `y`, the point `y` lies in the polar of the translate
`K - z` when `h_K (y) - ⟪z, y⟫ ≤ 1`, and only then, where `h_K (y)` is the support function
`suppFunc K` of `K` at the functional `⟪·, y⟫`.

Source: derived here. -/
theorem mem_polarSet_translate_iff (hK : IsCompact K) (hne : K.Nonempty) (z y : E) :
    y ∈ polarSet ((fun x => x - z) '' K) ↔ suppFunc K (innerSL ℝ y) - inner ℝ z y ≤ 1 := by
  constructor
  · intro h
    have : suppFunc K (innerSL ℝ y) ≤ 1 + inner ℝ z y :=
      suppFunc_le_of_inner_le hne fun x hx => by
        have := h (x - z) ⟨x, hx, rfl⟩
        rw [inner_sub_left] at this
        linarith
    linarith
  · rintro h _ ⟨x, hx, rfl⟩
    have := inner_le_suppFunc hK hx y
    rw [inner_sub_left]
    linarith

end Support

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

-- The gauge `h_K y - ⟪z, y⟫` of the polar of the translate `K - z`.
private noncomputable def gaugeAt (K : Set E) (z y : E) : ℝ :=
  suppFunc K (innerSL ℝ y) - inner ℝ z y

private theorem gaugeAt_smul (hK : IsCompact K) (hne : K.Nonempty) (z : E) {t : ℝ} (ht : 0 < t)
    (y : E) : gaugeAt K z (t • y) = t * gaugeAt K z y := by
  unfold gaugeAt
  rw [suppFunc_innerSL_smul hK hne ht, real_inner_smul_right]; ring

private theorem gaugeAt_nonneg (hK : IsCompact K) {z : E} (hz : z ∈ K) (y : E) :
    0 ≤ gaugeAt K z y := by
  unfold gaugeAt
  have := inner_le_suppFunc hK hz y
  linarith

private theorem sublevel_gaugeAt (hK : IsCompact K) (hne : K.Nonempty) (z : E) :
    {y | gaugeAt K z y ≤ 1} = polarSet ((fun x => x - z) '' K) := by
  ext y
  rw [mem_polarSet_translate_iff hK hne]
  rfl

private theorem gaugeAt_ge {z : E} {r : ℝ} (hK : IsCompact K) (hr : 0 ≤ r)
    (hball : closedBall z r ⊆ K) (y : E) : r * ‖y‖ ≤ gaugeAt K z y :=
  mul_norm_le_suppFunc_innerSL_sub hK hr hball y

private theorem gaugeAt_le {z : E} {R : ℝ} (hne : K.Nonempty) (hR : K ⊆ closedBall 0 R) (y : E) :
    gaugeAt K z y ≤ (R + ‖z‖) * ‖y‖ := by
  unfold gaugeAt
  have h1 := suppFunc_innerSL_le_mul_norm hne hR y
  have h2 : -inner ℝ z y ≤ ‖z‖ * ‖y‖ := by
    have := abs_real_inner_le_norm z y
    linarith [neg_abs_le (inner ℝ z y)]
  nlinarith

omit [InnerProductSpace ℝ E] in
private theorem exists_ball_subset {z : E} (hz : z ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ K := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine ⟨ε / 2, half_pos hε, fun x hx => interior_subset (h ?_)⟩
  rw [mem_closedBall] at hx
  rw [mem_ball]
  linarith

end Gauge

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- **The volume of the polar of a translate.** For a set `K` in a finite-dimensional real inner
product space `E` and a point `z`, the volume `Φ_K (z) = vol ((K - z)°)` of the polar body of the
translate `K - z = {x - z : x ∈ K}`, where the polar of `A` is `{y : ⟪x, y⟫ ≤ 1 for all x ∈ A}`
(`MetaMathlibExt.polarSet`). The volume is the Lebesgue measure of `E` (its Haar measure normalized
by an orthonormal basis), as a real number: it is finite for a compact set and a point in its
interior, and is `0` when infinite.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 2, the polar body of
K with respect to a point x; page 3, formula (1) for its volume; arXiv version
1)][meyer1998santalo]. -/
noncomputable def santaloFunction (K : Set E) (z : E) : ℝ :=
  volume.real (polarSet ((fun x => x - z) '' K))


omit [FiniteDimensional ℝ E] in
private theorem measurable_gaugeAt (hK : IsCompact K) (z : E) : Measurable (gaugeAt K z) := by
  unfold gaugeAt
  exact ((continuous_suppFunc_innerSL hK).sub
    (by fun_prop : Continuous fun y : E => inner ℝ z y)).measurable

-- The exponential integral `∫ exp (⟪z, y⟫ - h_K y) dy = n! * vol ((K - z)°)`.
private theorem lintegral_exp_sub_suppFunc (hK : IsCompact K) (hne : K.Nonempty) {z : E}
    (hz : z ∈ K) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (inner ℝ z y - suppFunc K (innerSL ℝ y))) =
      (finrank ℝ E).factorial * volume (polarSet ((fun x => x - z) '' K)) := by
  have h := lintegral_exp_neg_of_homogeneous volume (measurable_gaugeAt hK z)
    (gaugeAt_nonneg hK hz) (fun t ht y => gaugeAt_smul hK hne z ht y)
  rw [sublevel_gaugeAt hK hne] at h
  simp only [gaugeAt, neg_sub] at h
  exact h

private theorem measure_polar_lt_top (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    volume (polarSet ((fun x => x - z) '' K)) < ⊤ := by
  obtain ⟨r, hr, hball⟩ := exists_ball_subset hz
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  refine lt_of_le_of_lt (measure_mono (t := closedBall 0 (1 / r)) ?_) measure_closedBall_lt_top
  intro y hy
  rw [← sublevel_gaugeAt hK hne, mem_ofPred_eq] at hy
  have := gaugeAt_ge hK hr.le hball y
  rw [mem_closedBall_zero_iff, le_div_iff₀ hr]
  linarith

private theorem measure_polar_pos (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    0 < volume (polarSet ((fun x => x - z) '' K)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  have hpos : 0 < max R 0 + ‖z‖ + 1 := by positivity
  refine lt_of_lt_of_le (Metric.measure_closedBall_pos volume (0 : E)
    (by positivity : 0 < 1 / (max R 0 + ‖z‖ + 1))) (measure_mono ?_)
  intro y hy
  rw [← sublevel_gaugeAt hK hne, mem_ofPred_eq]
  rw [mem_closedBall_zero_iff, le_div_iff₀ hpos] at hy
  have := gaugeAt_le (z := z) hne (hR.trans (closedBall_subset_closedBall (le_max_left R 0))) y
  nlinarith [norm_nonneg y, norm_nonneg z, le_max_right R 0]

-- The integrand of the exponential integral.
private noncomputable abbrev expIntegrand (K : Set E) (z y : E) : ℝ :=
  Real.exp (inner ℝ z y - suppFunc K (innerSL ℝ y))

omit [FiniteDimensional ℝ E] in
private theorem measurable_expIntegrand (hK : IsCompact K) (z : E) :
    Measurable (expIntegrand K z) := by
  unfold expIntegrand
  exact (Real.continuous_exp.comp ((by fun_prop : Continuous fun y : E => inner ℝ z y).sub
    (continuous_suppFunc_innerSL hK))).measurable

private theorem integrable_expIntegrand (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    Integrable (expIntegrand K z) := by
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  refine ⟨(measurable_expIntegrand hK z).aestronglyMeasurable, ?_⟩
  have h := lintegral_exp_sub_suppFunc hK hne (interior_subset hz)
  unfold expIntegrand
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le), h]
  exact ENNReal.mul_lt_top (by simp) (measure_polar_lt_top hK hz)

-- The volume of the polar is the exponential integral divided by `n!`.
private theorem santaloFunction_eq (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    santaloFunction K z = (∫ y, expIntegrand K z y) / (finrank ℝ E).factorial := by
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  have hfac : ((finrank ℝ E).factorial : ℝ) ≠ 0 := by positivity
  unfold expIntegrand
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
    (measurable_expIntegrand hK z).aestronglyMeasurable]
  rw [lintegral_exp_sub_suppFunc hK hne (interior_subset hz), santaloFunction,
    Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp


-- Two different points `z`, `z'` give a null set of directions with `⟪z, y⟫ = ⟪z', y⟫`.
private theorem volume_inner_eq_zero {z z' : E} (h : z ≠ z') :
    volume {y : E | inner ℝ z y = inner ℝ z' y} = 0 := by
  have hsub : {y : E | inner ℝ z y = inner ℝ z' y} = (LinearMap.ker
      ((innerSL ℝ (z - z') : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) : Set E) := by
    ext y
    simp [sub_eq_zero]
  rw [hsub]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have h1 : (z - z') ∈ LinearMap.ker ((innerSL ℝ (z - z') : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
    rw [htop]; trivial
  have h2 : inner ℝ (z - z') (z - z') = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using h1
  exact h (sub_eq_zero.mp (inner_self_eq_zero.mp h2))

/-- **`Φ_K` is strictly convex on the interior.** For a compact convex set `K` in a
finite-dimensional real inner product space, the volume of the polar of the translate `K - z` is a
strictly convex function of `z` on the interior of `K`.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (proof of Proposition 1
(i), pp. 3–4; arXiv version 1)][meyer1998santalo] proves this through a spherical integral formula
for the volume of the polar; the proof here is derived here, through the exponential integral. -/
theorem strictConvexOn_santaloFunction (hK : IsCompact K) (hconv : Convex ℝ K) :
    StrictConvexOn ℝ (interior K) (santaloFunction K) := by
  refine ⟨hconv.interior, fun z hz z' hz' hne a b ha hb hab => ?_⟩
  have hmid : a • z + b • z' ∈ interior K := hconv.interior hz hz' ha.le hb.le hab
  have hfac : (0 : ℝ) < (finrank ℝ E).factorial := by positivity
  rw [santaloFunction_eq hK hz, santaloFunction_eq hK hz', santaloFunction_eq hK hmid]
  simp only [smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hfac]
  have hI := integrable_expIntegrand hK hz
  have hI' := integrable_expIntegrand hK hz'
  have hIm := integrable_expIntegrand hK hmid
  have hupper : Integrable (fun y => a * expIntegrand K z y + b * expIntegrand K z' y) :=
    (hI.const_mul a).add (hI'.const_mul b)
  -- the pointwise convexity inequality
  have hle : ∀ y, expIntegrand K (a • z + b • z') y ≤
      a * expIntegrand K z y + b * expIntegrand K z' y := by
    intro y
    have e : inner ℝ (a • z + b • z') y - suppFunc K (innerSL ℝ y) =
        a • (inner ℝ z y - suppFunc K (innerSL ℝ y)) +
          b • (inner ℝ z' y - suppFunc K (innerSL ℝ y)) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [smul_eq_mul]
      linear_combination (suppFunc K (innerSL ℝ y)) * hab
    have := convexOn_exp.2 (Set.mem_univ (inner ℝ z y - suppFunc K (innerSL ℝ y)))
      (Set.mem_univ (inner ℝ z' y - suppFunc K (innerSL ℝ y))) ha.le hb.le hab
    simp only [expIntegrand]
    rw [e]
    exact this
  have hlt : ∀ y, inner ℝ z y ≠ inner ℝ z' y → expIntegrand K (a • z + b • z') y <
      a * expIntegrand K z y + b * expIntegrand K z' y := by
    intro y hy
    have e : inner ℝ (a • z + b • z') y - suppFunc K (innerSL ℝ y) =
        a • (inner ℝ z y - suppFunc K (innerSL ℝ y)) +
          b • (inner ℝ z' y - suppFunc K (innerSL ℝ y)) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [smul_eq_mul]
      linear_combination (suppFunc K (innerSL ℝ y)) * hab
    have hne' : inner ℝ z y - suppFunc K (innerSL ℝ y) ≠ inner ℝ z' y - suppFunc K (innerSL ℝ y) :=
      fun h => hy (by linarith)
    have := strictConvexOn_exp.2 (Set.mem_univ (inner ℝ z y - suppFunc K (innerSL ℝ y)))
      (Set.mem_univ (inner ℝ z' y - suppFunc K (innerSL ℝ y))) hne' ha hb hab
    simp only [expIntegrand]
    rw [e]
    exact this
  -- the difference is nonnegative and positive off a null set
  have hdiff : Integrable (fun y => a * expIntegrand K z y + b * expIntegrand K z' y -
      expIntegrand K (a • z + b • z') y) := hupper.sub hIm
  have hpos : 0 < ∫ y, (a * expIntegrand K z y + b * expIntegrand K z' y -
      expIntegrand K (a • z + b • z') y) := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun y => by
      simpa using sub_nonneg.mpr (hle y)) hdiff]
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have hnull : volume {y : E | inner ℝ z y = inner ℝ z' y} = 0 := volume_inner_eq_zero hne
    have hsub : (Set.univ : Set E) ⊆ {y : E | inner ℝ z y = inner ℝ z' y} ∪
        Function.support (fun y => a * expIntegrand K z y + b * expIntegrand K z' y -
          expIntegrand K (a • z + b • z') y) := by
      intro y _
      by_cases hy : inner ℝ z y = inner ℝ z' y
      · exact Or.inl hy
      · exact Or.inr (by
          have := hlt y hy
          simp only [Function.mem_support]
          linarith)
    have h1 := measure_mono (μ := volume) hsub
    have h2 := measure_union_le (μ := volume) {y : E | inner ℝ z y = inner ℝ z' y}
      (Function.support (fun y => a * expIntegrand K z y + b * expIntegrand K z' y -
        expIntegrand K (a • z + b • z') y))
    rw [hnull, h0, zero_add] at h2
    exact (isOpen_univ.measure_pos volume ⟨z, trivial⟩).ne' (le_antisymm (h1.trans h2) bot_le)
  rw [integral_sub hupper hIm, integral_add (hI.const_mul a) (hI'.const_mul b),
    integral_const_mul, integral_const_mul] at hpos
  simpa [smul_eq_mul] using (by linarith : _ < _)


-- A subadditivity bound for the gauge.
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaugeAt_add_le (hK : IsCompact K) (hne : K.Nonempty) (z y₁ y₂ : E) :
    gaugeAt K z (y₁ + y₂) ≤ gaugeAt K z y₁ + gaugeAt K z y₂ := by
  unfold gaugeAt
  have := suppFunc_innerSL_add_le hK hne y₁ y₂
  rw [inner_add_right]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
-- At a boundary point of a convex body there is a supporting direction.
private theorem exists_support_direction [CompleteSpace E] (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {w : E} (hw : w ∈ frontier K) :
    ∃ u : E, u ≠ 0 ∧ ∀ x ∈ K, inner ℝ x u ≤ inner ℝ w u := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hw.2
  set u := (InnerProductSpace.toDual ℝ E).symm f with hu
  have hfu : ∀ x, f x = inner ℝ u x := fun x => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
  have hcl : closure (interior K) = K := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hK.isClosed.closure_eq]
  refine ⟨u, ?_, fun x hx => ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [hfu, hfu, h0] at this
    simp at this
  · have hx' : x ∈ closure (interior K) := by rw [hcl]; exact hx
    have hle : closure (interior K) ⊆ {a | f a ≤ f w} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    have := hle hx'
    simp only [mem_ofPred_eq, hfu] at this
    rw [real_inner_comm u x, real_inner_comm u w]
    exact this

-- The polar of `K - w` has infinite volume at a boundary point `w`.
private theorem measure_polar_frontier (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {w : E} (hw : w ∈ frontier K) :
    volume (polarSet ((fun x => x - w) '' K)) = ⊤ := by
  obtain ⟨u, hu0, hu⟩ := exists_support_direction hK hconv hint hw
  have hwK : w ∈ K := hK.isClosed.frontier_subset hw
  have hne : K.Nonempty := ⟨w, hwK⟩
  have hgu : gaugeAt K w u = 0 := by
    refine le_antisymm ?_ (gaugeAt_nonneg hK hwK u)
    have := suppFunc_le_of_inner_le hne (y := u) (c := inner ℝ w u) fun x hx => hu x hx
    unfold gaugeAt
    linarith
  have hg0 : gaugeAt K w 0 = 0 := by
    unfold gaugeAt
    rw [suppFunc_innerSL_zero hK hne]; simp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set C : ℝ := max R 0 + ‖w‖ + 1 with hC
  have hCpos : 0 < C := by positivity
  have hgC : ∀ v, gaugeAt K w v ≤ C * ‖v‖ := fun v => by
    have := gaugeAt_le (z := w) hne (hR.trans (closedBall_subset_closedBall (le_max_left R 0))) v
    nlinarith [norm_nonneg v, norm_nonneg w, le_max_right R 0]
  set ρ : ℝ := 1 / C with hρ
  have hρpos : 0 < ρ := by positivity
  -- balls of radius `ρ` about the points `t • u` lie in the polar
  have hball : ∀ t : ℝ, 0 ≤ t → ball (t • u) ρ ⊆ polarSet ((fun x => x - w) '' K) := by
    intro t ht y hy
    rw [← sublevel_gaugeAt hK hne, mem_ofPred_eq]
    have h1 : gaugeAt K w (t • u) = 0 := by
      rcases ht.eq_or_lt with h | h
      · rw [← h, zero_smul]; exact hg0
      · rw [gaugeAt_smul hK hne w h, hgu, mul_zero]
    have h2 : gaugeAt K w (y - t • u) ≤ C * ‖y - t • u‖ := hgC _
    have h3 : ‖y - t • u‖ < ρ := by simpa [dist_eq_norm] using hy
    have h4 : C * ‖y - t • u‖ < 1 := by
      calc C * ‖y - t • u‖ < C * ρ := mul_lt_mul_of_pos_left h3 hCpos
        _ = 1 := by rw [hρ]; field_simp
    have := gaugeAt_add_le hK hne w (t • u) (y - t • u)
    rw [add_sub_cancel] at this
    linarith
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set a : ℝ := 2 * ρ / ‖u‖ with ha
  have hapos : 0 < a := by positivity
  let B : ℕ → Set E := fun k => ball (((k : ℝ) * a) • u) ρ
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro j k hjk
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_pos hapos]
    have hjk' : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have : (j : ℤ) ≠ k := fun h => hjk (by exact_mod_cast h)
      have h1 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast h1
    calc ρ + ρ = |(j : ℝ) - k| * 0 + 2 * ρ := by ring
      _ ≤ |(j : ℝ) - k| * (2 * ρ) := by nlinarith
      _ = |(j : ℝ) - k| * a * ‖u‖ := by rw [ha]; field_simp
  have hpos : (0 : ℝ≥0∞) < volume (ball (0 : E) ρ) := measure_ball_pos volume 0 hρpos
  have hvol : volume (⋃ k, B k) = ⊤ := by
    rw [measure_iUnion hdisj (fun k => measurableSet_ball)]
    have : ∀ k, volume (B k) = volume (ball (0 : E) ρ) := fun k =>
      Measure.addHaar_ball_center volume _ ρ
    simp_rw [this]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  refine top_le_iff.mp (hvol ▸ measure_mono ?_)
  exact iUnion_subset fun k => hball _ (by positivity)


-- The exponential integral, as an extended real number.
private noncomputable abbrev expIntegral (K : Set E) (z : E) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (expIntegrand K z y)

-- The exponential integral is lower semicontinuous in `z`, by Fatou's lemma.
private theorem lowerSemicontinuous_expIntegral (hK : IsCompact K) :
    LowerSemicontinuous (expIntegral K) := by
  intro z M hM
  have hcont : ∀ y, Continuous fun z' : E => expIntegrand K z' y := fun y => by
    unfold expIntegrand
    exact Real.continuous_exp.comp ((continuous_id.inner continuous_const).sub continuous_const)
  have hfat := lintegral_liminf_le (μ := volume) (u := nhds z)
    (f := fun z' y => ENNReal.ofReal (expIntegrand K z' y))
    (fun z' => (measurable_expIntegrand hK z').ennreal_ofReal)
  have hlim : ∀ y, Filter.liminf (fun z' => ENNReal.ofReal (expIntegrand K z' y)) (nhds z) =
      ENNReal.ofReal (expIntegrand K z y) := fun y =>
    ((ENNReal.continuous_ofReal.comp (hcont y)).tendsto z).liminf_eq
  simp only [hlim] at hfat
  exact Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hM hfat)

-- The exponential integral is infinite at a boundary point.
private theorem expIntegral_frontier (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {w : E} (hw : w ∈ frontier K) : expIntegral K w = ⊤ := by
  have hwK : w ∈ K := hK.isClosed.frontier_subset hw
  have h := lintegral_exp_sub_suppFunc hK ⟨w, hwK⟩ hwK
  rw [measure_polar_frontier hK hconv hint hw, ENNReal.mul_top (by positivity)] at h
  exact h

-- The volume of the polar through the exponential integral.
private theorem santaloFunction_eq_toReal (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    santaloFunction K z = (expIntegral K z).toReal / (finrank ℝ E).factorial := by
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  have hfac : ((finrank ℝ E).factorial : ℝ) ≠ 0 := by positivity
  have h : expIntegral K z = (finrank ℝ E).factorial *
      volume (polarSet ((fun x => x - z) '' K)) :=
    lintegral_exp_sub_suppFunc hK hne (interior_subset hz)
  rw [h, santaloFunction, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp

private theorem expIntegral_lt_top (hK : IsCompact K) {z : E} (hz : z ∈ interior K) :
    expIntegral K z < ⊤ := by
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  have h : expIntegral K z = (finrank ℝ E).factorial *
      volume (polarSet ((fun x => x - z) '' K)) :=
    lintegral_exp_sub_suppFunc hK hne (interior_subset hz)
  rw [h]
  exact ENNReal.mul_lt_top (by simp) (measure_polar_lt_top hK hz)

/-- **`Φ_K` blows up at the boundary.** For a compact convex set `K` with nonempty interior and
a boundary point `w`, the volume of the polar of the translate `K - z` tends to `+∞` as `z`
tends to `w` through the interior of `K`.

Source: derived here, from the lower semicontinuity of the exponential integral and its infinite
value at `w`. The graph page cites [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*
(§10.5, Theorem 10.5.7, pp. 545–547)][schneider2014convex] for its whole statement; that book was
not read here. -/
theorem tendsto_santaloFunction_atTop (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {w : E} (hw : w ∈ frontier K) :
    Filter.Tendsto (santaloFunction K) (nhdsWithin w (interior K)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hfac : (0 : ℝ) < (finrank ℝ E).factorial := by positivity
  have hM : ENNReal.ofReal (M * (finrank ℝ E).factorial) < expIntegral K w := by
    rw [expIntegral_frontier hK hconv hint hw]; exact ENNReal.ofReal_lt_top
  have hev : ∀ᶠ z in nhds w, ENNReal.ofReal (M * (finrank ℝ E).factorial) < expIntegral K z :=
    lowerSemicontinuous_expIntegral hK w _ hM
  have hev' : ∀ᶠ z in nhdsWithin w (interior K),
      ENNReal.ofReal (M * (finrank ℝ E).factorial) < expIntegral K z ∧ z ∈ interior K :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hev'] with z ⟨hz, hzint⟩
  rw [santaloFunction_eq_toReal hK hzint, le_div_iff₀ hfac]
  rcases le_or_gt (M * (finrank ℝ E).factorial) 0 with h0 | h0
  · exact h0.trans ENNReal.toReal_nonneg
  · exact ((ENNReal.ofReal_lt_iff_lt_toReal h0.le (expIntegral_lt_top hK hzint).ne).mp hz).le

/-- **The Santaló point.** A point `s` of the interior of `K` is a Santaló point of `K` when it
minimizes the volume of the polar of the translate `K - z` over the interior of `K`: `s` lies in
the interior of `K` and `Φ_K (s) ≤ Φ_K (z)` for every `z` in it.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 1, the
introduction; arXiv version 1)][meyer1998santalo] calls the unique point of the interior of `K`
that minimizes the volume `|K^x|` of the polar the Santaló point of `K`. -/
def IsSantaloPoint (K : Set E) (s : E) : Prop :=
  s ∈ interior K ∧ IsMinOn (santaloFunction K) (interior K) s

/-- **A Santaló point exists.** A compact convex set with nonempty interior in a
finite-dimensional real inner product space has a point that minimizes `Φ_K` over its interior.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 1, the
introduction; arXiv version 1)][meyer1998santalo] states that there is such a point, and that it is
unique; the proof here is derived here, by minimizing the lower semicontinuous exponential integral
over `K`, where it is infinite on the boundary. -/
theorem exists_isSantaloPoint (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) : ∃ s, IsSantaloPoint K s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z₀, hz₀⟩ := hint
  obtain ⟨s, hsK, hmin⟩ := (lowerSemicontinuous_expIntegral hK).lowerSemicontinuousOn K
    |>.exists_isMinOn ⟨z₀, interior_subset hz₀⟩ hK
  have hsint : s ∈ interior K := by
    by_contra hsn
    have hfr : s ∈ frontier K := ⟨subset_closure hsK, hsn⟩
    have h : expIntegral K s ≤ expIntegral K z₀ := hmin (interior_subset hz₀)
    rw [expIntegral_frontier hK hconv ⟨z₀, hz₀⟩ hfr] at h
    exact absurd (expIntegral_lt_top hK hz₀) (not_lt.mpr h)
  refine ⟨s, hsint, isMinOn_iff.mpr fun z hz => ?_⟩
  rw [santaloFunction_eq_toReal hK hsint, santaloFunction_eq_toReal hK hz]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact ENNReal.toReal_mono (expIntegral_lt_top hK hz).ne (hmin (interior_subset hz))

/-- **A Santaló point is unique.** Two Santaló points of a compact convex set coincide.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 4, the proof of
Proposition 1 (iii); arXiv version 1)][meyer1998santalo] states that the volume of the polar has a
unique minimum at the Santaló point; the proof here is derived here, from the strict convexity of
`Φ_K`. -/
theorem IsSantaloPoint.unique (hK : IsCompact K) (hconv : Convex ℝ K) {s s' : E}
    (hs : IsSantaloPoint K s) (hs' : IsSantaloPoint K s') : s = s' := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • s' ∈ interior K :=
    hconv.interior hs.1 hs'.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_santaloFunction hK hconv).2 hs.1 hs'.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := isMinOn_iff.mp hs.2 _ hmid
  have h2 := isMinOn_iff.mp hs.2 _ hs'.1
  have h3 := isMinOn_iff.mp hs'.2 _ hs.1
  simp only [smul_eq_mul] at hlt
  linarith

/-- **Existence and uniqueness of the Santaló point.** A compact convex set with nonempty interior
in a finite-dimensional real inner product space has exactly one Santaló point, the minimizer of
`Φ_K` over its interior.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 1, the
introduction; arXiv version 1)][meyer1998santalo] states that there is a unique point `x₀` of the
interior of `K` at which the product `|K| |K^{x₀}|` of volumes is minimal, the Santaló point; the
proof here is derived here. The graph page cites [R. Schneider, *Convex Bodies: The
Brunn–Minkowski Theory* (§10.5, Theorem 10.5.7, pp. 545–547)][schneider2014convex]; that book was
not read here. -/
theorem existsUnique_isSantaloPoint (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) : ∃! s, IsSantaloPoint K s :=
  let ⟨s, hs⟩ := exists_isSantaloPoint hK hconv hint
  ⟨s, hs, fun _ h => h.unique hK hconv hs⟩


-- The polar of the translate `K + z` of a centrally symmetric set is the reflection of the polar of
-- `K - z`.
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem polarSet_neg_translate (hsymm : -K = K) (z : E) :
    polarSet ((fun x => x - -z) '' K) = (fun y : E => (-1 : ℝ) • y) ⁻¹'
      polarSet ((fun x => x - z) '' K) := by
  have hneg : ∀ x ∈ K, -x ∈ K := fun x hx => by
    rw [← hsymm]; exact Set.neg_mem_neg.mpr hx
  ext y
  simp only [mem_preimage]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    have := h (-x - -z) ⟨-x, hneg x hx, rfl⟩
    rw [real_inner_smul_right]
    have e : inner ℝ (-x - -z) y = -inner ℝ (x - z) y := by
      rw [← inner_neg_left]; congr 1; abel
    linarith
  · rintro h _ ⟨x, hx, rfl⟩
    have := h (-x - z) ⟨-x, hneg x hx, rfl⟩
    rw [real_inner_smul_right] at this
    have e : inner ℝ (x - -z) y = -inner ℝ (-x - z) y := by
      rw [← inner_neg_left]; congr 1; abel
    linarith

-- Reflecting the center of a centrally symmetric set does not change the volume of the polar.
private theorem santaloFunction_neg (hsymm : -K = K) (z : E) :
    santaloFunction K (-z) = santaloFunction K z := by
  unfold santaloFunction
  rw [polarSet_neg_translate hsymm z, Measure.real, Measure.real,
    Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem neg_mem_interior (hsymm : -K = K) {z : E} (hz : z ∈ interior K) :
    -z ∈ interior K := by
  have hopen : IsOpen ((fun x : E => -x) ⁻¹' interior K) := isOpen_interior.preimage continuous_neg
  have hsub : (fun x : E => -x) ⁻¹' interior K ⊆ K := fun p hp => by
    have hp' : -p ∈ K := interior_subset hp
    rw [← hsymm]
    simpa using Set.neg_mem_neg.mpr hp'
  have := interior_maximal hsub hopen
  exact this (by simpa using hz)

/-- **The Santaló point of a centrally symmetric body is the center.** If a compact convex set
`K` with nonempty interior in a finite-dimensional real inner product space satisfies `-K = K`,
then the origin is its Santaló point.

Source: derived here, from the uniqueness of the Santaló point and the symmetry
`Φ_K (-z) = Φ_K (z)`. The graph page cites [R. Schneider, *Convex Bodies: The Brunn–Minkowski
Theory* (§10.5, Theorem 10.5.7, pp. 545–547)][schneider2014convex] for this clause; that book was
not read here. -/
theorem isSantaloPoint_zero_of_neg_eq (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsymm : -K = K) : IsSantaloPoint K 0 := by
  obtain ⟨s, hs⟩ := exists_isSantaloPoint hK hconv hint
  have hs' : IsSantaloPoint K (-s) := by
    refine ⟨neg_mem_interior hsymm hs.1, isMinOn_iff.mpr fun z hz => ?_⟩
    rw [santaloFunction_neg hsymm]
    have := isMinOn_iff.mp hs.2 (-z) (neg_mem_interior hsymm hz)
    rwa [santaloFunction_neg hsymm] at this
  have hneg : -s = s := hs'.unique hK hconv hs
  have h0 : s = 0 := by
    have h2 : (2 : ℝ) • s = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel s
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [← h0]
  exact hs

end Measure

end MathlibExt.Geometry.Convex
