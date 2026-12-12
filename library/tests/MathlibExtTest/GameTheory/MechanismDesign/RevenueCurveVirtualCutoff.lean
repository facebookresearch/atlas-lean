/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Examples for the virtual CDF between the cutoffs `1` and `γ`

* **Positive example.** The triangle `tri u = min (2u) (2(1-u)/3)` has `tri 0 = 0`, maximum `1/2`
  at `q = 1/4`, so `v = 2`, and right slope `2` on `(0, 1/4)` and `-2/3` on `[1/4, 1)`. Its
  virtual value is `2` with probability `1/4` and `-2/3` otherwise. With `γ = 2` the theorem
  gives `∫₁² D = 3/4`; independently, the virtual law gives `D(3/2) = 3/4` directly from the
  pushforward of the uniform quantile.
* **Values below the cutoff.** `D(x) = 3/4` for `x ∈ (0, 1]`, including the endpoint `x = 1`.
* **Falsification: the slope hypothesis below `q` is needed.** The curve `half u = min (u/2)
  ((1-u)/6)` has the same shape with right slope `1/2` on `(0, 1/4)`, so it fails
  `∂₊r ≥ 1` there. Its virtual values are at most `1/2`, so `D = 1` on `(1/2, ∞)` and
  `∫₁² D = 1`, while the formula `γ - 1 + q - v q` with `q = 1/4`, `v = 1/2` would give `9/8`.
* **A loose bound `γ`.** For the triangle the right slopes are at most `2`, so `γ = 3` is a bound
  that is not attained. The theorem gives `∫₁³ D = 7/4`, which differs from the value `3/4` at the
  least bound `γ = 2`; reusing that value for `γ = 3` is rejected.
* **The endpoint atom at `1`.** The curve `min(u, 1 - u)` has right slope exactly `1` on
  `(0, 1/2)`, so the virtual value has an atom at `1` of mass `1/2`. The theorem gives
  `D(1) = 1 - q = 1/2`, while `D(x) = 1` for every `x > 1`: the right limit `D(1⁺)` is not `1 - q`,
  and the assertion `D(3/2) = 1 - q` is rejected. This curve meets the slope hypothesis used here
  but not the paper's constraint (C1), which also asks for a monopoly price above `1`: here
  `r(q) / q = 1`.
* **The quantile `q = 0`.** The zero curve has maximizer `q = 0`, the slope hypothesis is vacuous
  and every `v` satisfies `r(0) = v · 0`; the theorem gives `∫₁² D = 1 = γ - 1` for any `v`, and
  the virtual law, a point mass at `0`, gives `D = 1` on `(0, ∞)` directly. The other maximizer
  `q = 1/2` fails the slope hypothesis, and the value `3/2` its formula would give is rejected.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff

/-! ### The triangle -/

noncomputable def tri (u : ℝ) : ℝ := min (2 * u) (2 * (1 - u) / 3)

lemma tri_concave : ConcaveOn ℝ (Icc 0 1) tri := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

lemma tri_continuous : ContinuousOn tri (Icc 0 1) :=
  ContinuousOn.inf (by fun_prop) (by fun_prop)

lemma tri_zero : tri 0 = 0 := by
  unfold tri; rw [min_eq_left (by norm_num)]; norm_num

lemma tri_quarter : tri (1 / 4) = 2 * (1 / 4) := by
  unfold tri; rw [min_eq_left (by norm_num)]

lemma tri_le : ∀ x ∈ Icc (0 : ℝ) 1, tri x ≤ tri (1 / 4) := by
  intro x _
  rw [tri_quarter]
  unfold tri
  rcases le_total x (1 / 4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma quarter_mem : (1 / 4 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩

lemma rightSlope_tri_lt {u : ℝ} (hu : u < 1 / 4) : rightSlope tri u = 2 := by
  have heq : tri =ᶠ[𝓝[Ioi u] u] fun x => 2 * x := by
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact min_eq_left (by linarith [hx.2])
  have hpt : tri u = 2 * u := min_eq_left (by linarith)
  change derivWithin tri (Ioi u) u = 2
  rw [heq.derivWithin_eq hpt]
  exact ((hasDerivAt_id' u).const_mul 2).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi u) |>.trans (by ring)

lemma rightSlope_tri_ge {u : ℝ} (hu : 1 / 4 ≤ u) : rightSlope tri u = -(2 / 3) := by
  have heq : tri =ᶠ[𝓝[Ioi u] u] fun x => 2 * (1 - x) / 3 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : u < x)
    exact min_eq_right (by linarith)
  have hpt : tri u = 2 * (1 - u) / 3 := min_eq_right (by linarith)
  change derivWithin tri (Ioi u) u = -(2 / 3)
  rw [heq.derivWithin_eq hpt]
  have h : HasDerivAt (fun x : ℝ => 2 * (1 - x) / 3) (-(2 / 3)) u := by
    have := (((hasDerivAt_id' u).const_sub 1).const_mul 2).div_const 3
    convert this using 1; ring
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

lemma tri_C1 : ∀ u ∈ Ioo 0 (1 / 4 : ℝ), 1 ≤ rightSlope tri u := fun u hu => by
  rw [rightSlope_tri_lt hu.2]; norm_num

lemma tri_top : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope tri u ≤ 2 := fun u _ => by
  rcases lt_or_ge u (1 / 4) with h | h
  · rw [rightSlope_tri_lt h]
  · rw [rightSlope_tri_ge h]; norm_num

/-- **Positive example.** `∫₁² Pr[Φ < x] dx = 3/4` for the triangle (`q = 1/4`, `v = 2`). -/
theorem integral_tri : ∫ x in (1 : ℝ)..2, (virtualLaw tri).real (Iio x) = 3 / 4 := by
  have h := (integral_virtualLaw_real_Iio_eq tri_concave tri_continuous tri_zero quarter_mem
    tri_le tri_quarter tri_C1 (by norm_num) tri_top).2
  rw [h]; norm_num

/-- Below the cutoff, including `x = 1`: `D(x) = 3/4`. -/
example : (virtualLaw tri).real (Iio 1) = 3 / 4 ∧ (virtualLaw tri).real (Iio (1 / 2)) = 3 / 4 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [virtualLaw_real_Iio_eq_of_le_one tri_concave quarter_mem tri_le tri_C1
      ⟨by norm_num, by norm_num⟩]
    norm_num

/-- **Independent check of the integrand.** From the definition of the virtual law as the
pushforward of the uniform quantile on `(0, 1]` by the right slope, `D(3/2) = 3/4`: the quantiles
in `(0, 1]` with right slope below `3/2` are exactly `[1/4, 1]`. -/
theorem virtualCDF_tri_three_halves : (virtualLaw tri).real (Iio (3 / 2)) = 3 / 4 := by
  have hset : rightSlope tri ⁻¹' Iio (3 / 2) ∩ Ioc 0 1 = Icc (1 / 4) 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h, _, h1⟩
      refine ⟨?_, h1⟩
      by_contra hlt
      push Not at hlt
      rw [rightSlope_tri_lt hlt] at h; norm_num at h
    · rintro ⟨h0, h1⟩
      exact ⟨by rw [rightSlope_tri_ge h0]; norm_num, by linarith, h1⟩
  have hm : Measurable (rightSlope tri) := measurable_derivWithin_Ioi tri
  rw [measureReal_def, virtualLaw, Measure.map_apply hm measurableSet_Iio, quantileLaw,
    Measure.restrict_apply (hm measurableSet_Iio)]
  change (volume (rightSlope tri ⁻¹' Iio (3 / 2) ∩ Ioc 0 1)).toReal = 3 / 4
  rw [hset, Real.volume_Icc]
  norm_num

/-- The integrand of the positive example agrees with the independent check at `x = 3/2`. -/
example : (virtualLaw tri).real (Iio (3 / 2)) = 1 - 1 / 4 := by
  rw [virtualCDF_tri_three_halves]; norm_num

/-! ### Falsification: dropping the slope hypothesis below `q` -/

noncomputable def half (u : ℝ) : ℝ := min (u / 2) ((1 - u) / 6)

lemma rightSlope_half_le (u : ℝ) : rightSlope half u ≤ 1 / 2 := by
  rcases lt_or_ge u (1 / 4) with hu | hu
  · have heq : half =ᶠ[𝓝[Ioi u] u] fun x => x / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hu] with x hx
      exact min_eq_left (by linarith [hx.2])
    have hpt : half u = u / 2 := min_eq_left (by linarith)
    change derivWithin half (Ioi u) u ≤ 1 / 2
    rw [heq.derivWithin_eq hpt, ((hasDerivAt_id' u).div_const 2).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi u)]
  · have heq : half =ᶠ[𝓝[Ioi u] u] fun x => (1 - x) / 6 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : u < x)
      exact min_eq_right (by linarith)
    have hpt : half u = (1 - u) / 6 := min_eq_right (by linarith)
    change derivWithin half (Ioi u) u ≤ 1 / 2
    rw [heq.derivWithin_eq hpt, (((hasDerivAt_id' u).const_sub 1).div_const
      6).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    norm_num

lemma half_concave : ConcaveOn ℝ (Icc 0 1) half := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

/-- Without `∂₊r ≥ 1` below `q`, `∫₁² D = 1` for `half`, not the `9/8` that the formula with
`q = 1/4` and `v = 1/2` (so `half q = v q`) would give. -/
theorem integral_half_ne :
    ∫ x in (1 : ℝ)..2, (virtualLaw half).real (Iio x) = 1 ∧
      (∫ x in (1 : ℝ)..2, (virtualLaw half).real (Iio x)) ≠ 2 - 1 + 1 / 4 - 1 / 2 * (1 / 4) := by
  have hD : ∀ x ∈ Ioc (1 : ℝ) 2, (virtualLaw half).real (Iio x) = 1 := fun x hx => by
    rw [virtualLaw_real_Iio half_concave,
      virtualQuantile_eq_zero (γ := 1 / 2) (fun u _ => rightSlope_half_le u)
        (by linarith [hx.1])]
    simp
  have h1 : ∫ x in (1 : ℝ)..2, (virtualLaw half).real (Iio x) = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_fun measurableSet_Ioc hD]
    simp [Real.volume_real_Ioc_of_le (show (1 : ℝ) ≤ 2 by norm_num)]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩


/-! ### A loose upper bound on the virtual values -/

lemma tri_top3 : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope tri u ≤ 3 :=
  fun u hu => (tri_top u hu).trans (by norm_num)

/-- With the loose bound `γ = 3` (slopes are at most `2`, never `3`): `∫₁³ D = 7/4`. -/
theorem integral_tri_three : ∫ x in (1 : ℝ)..3, (virtualLaw tri).real (Iio x) = 7 / 4 := by
  have h := (integral_virtualLaw_real_Iio_eq tri_concave tri_continuous tri_zero quarter_mem
    tri_le tri_quarter tri_C1 (by norm_num) tri_top3).2
  rw [h]; norm_num

/-- The bound `3` is not attained: no right slope on `(0, 1)` reaches `3`. -/
example : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope tri u ≠ 3 := fun u hu =>
  ne_of_lt (lt_of_le_of_lt (tri_top u hu) (by norm_num))

/-- Rejected: the value at the least bound `γ = 2` is not the integral up to `γ = 3`. -/
example : (∫ x in (1 : ℝ)..3, (virtualLaw tri).real (Iio x)) ≠ 3 / 4 := by
  rw [integral_tri_three]; norm_num

/-! ### The endpoint atom at `1` -/

noncomputable def tent (u : ℝ) : ℝ := min u (1 - u)

lemma tent_concave : ConcaveOn ℝ (Icc 0 1) tent :=
  (concaveOn_id (convex_Icc 0 1)).inf ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]; have : b = 1 - a := by linarith
    subst this; ring)⟩

lemma tent_le : ∀ x ∈ Icc (0 : ℝ) 1, tent x ≤ tent (1 / 2) := by
  intro x _
  have h : tent (1 / 2) = 1 / 2 := by unfold tent; rw [min_eq_left (by norm_num)]
  rw [h]
  unfold tent
  rcases le_total x (1 / 2) with hx | hx
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (by linarith)

lemma rightSlope_tent_lt {u : ℝ} (hu : u < 1 / 2) : rightSlope tent u = 1 := by
  have heq : tent =ᶠ[𝓝[Ioi u] u] fun x => x := by
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact min_eq_left (by linarith [hx.2])
  have hpt : tent u = u := min_eq_left (by linarith)
  change derivWithin tent (Ioi u) u = 1
  rw [heq.derivWithin_eq hpt]
  exact (hasDerivAt_id' u).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

lemma rightSlope_tent_ge {u : ℝ} (hu : 1 / 2 ≤ u) : rightSlope tent u = -1 := by
  have heq : tent =ᶠ[𝓝[Ioi u] u] fun x => 1 - x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : u < x)
    exact min_eq_right (by linarith)
  have hpt : tent u = 1 - u := min_eq_right (by linarith)
  change derivWithin tent (Ioi u) u = -1
  rw [heq.derivWithin_eq hpt]
  have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub 1
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

lemma tent_C1 : ∀ u ∈ Ioo 0 (1 / 2 : ℝ), 1 ≤ rightSlope tent u := fun u hu => by
  rw [rightSlope_tent_lt hu.2]

lemma tent_top : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope tent u ≤ 1 := fun u _ => by
  rcases lt_or_ge u (1 / 2) with h | h
  · rw [rightSlope_tent_lt h]
  · rw [rightSlope_tent_ge h]; norm_num

/-- **Endpoint atom.** `D(1) = 1 - q = 1/2`, but `D(x) = 1` for every `x > 1`, so the right limit
at `1` is `1`, not `1 - q`; the assertion `D(3/2) = 1 - q` is rejected. -/
theorem tent_endpoint :
    (virtualLaw tent).real (Iio 1) = 1 / 2 ∧
      (∀ x : ℝ, 1 < x → (virtualLaw tent).real (Iio x) = 1) ∧
      (virtualLaw tent).real (Iio (3 / 2)) ≠ 1 - 1 / 2 := by
  have hq : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have habove : ∀ x : ℝ, 1 < x → (virtualLaw tent).real (Iio x) = 1 := fun x hx => by
    rw [virtualLaw_real_Iio tent_concave, virtualQuantile_eq_zero tent_top hx]; simp
  refine ⟨?_, habove, ?_⟩
  · rw [virtualLaw_real_Iio_eq_of_le_one tent_concave hq tent_le tent_C1
      ⟨by norm_num, le_rfl⟩]
    norm_num
  · rw [habove _ (by norm_num)]; norm_num

/-! ### The quantile `q = 0` -/

/-- The zero curve: every quantile maximizes it, and every right slope is `0`. -/
noncomputable def zeroCurve (_ : ℝ) : ℝ := 0

lemma rightSlope_zeroCurve (u : ℝ) : rightSlope zeroCurve u = 0 := by
  change derivWithin (fun _ : ℝ => (0 : ℝ)) (Ioi u) u = 0
  simp

/-- **`q = 0` with an arbitrary `v`.** `∫₁² Pr[Φ < x] dx = 1 = γ - 1`, whatever `v` is. -/
theorem integral_zeroCurve (v : ℝ) :
    ∫ x in (1 : ℝ)..2, (virtualLaw zeroCurve).real (Iio x) = 1 := by
  have h := (integral_virtualLaw_real_Iio_eq (r := zeroCurve) (q := 0) (v := v) (γ := 2)
    (concaveOn_const _ (convex_Icc 0 1)) continuousOn_const rfl ⟨le_rfl, zero_le_one⟩
    (fun _ _ => le_rfl) (by simp [zeroCurve]) (fun u hu => absurd hu.1 (not_lt.2 hu.2.le))
    (by norm_num) (fun u _ => by rw [rightSlope_zeroCurve]; norm_num)).2
  rw [h]; ring

/-- Independently: the virtual law of the zero curve is the point mass at `0`, so `D = 1` on
`(0, ∞)`, as the lower-cutoff result gives at `q = 0`. -/
example : (virtualLaw zeroCurve).real (Iio (1 / 2)) = 1 ∧
    (virtualLaw zeroCurve).real (Iio (3 / 2)) = 1 ∧
    (virtualLaw zeroCurve).real (Iio (1 / 2)) = 1 - 0 := by
  have hmap : virtualLaw zeroCurve = Measure.dirac 0 := by
    rw [virtualLaw, show rightSlope zeroCurve = fun _ => 0 from funext rightSlope_zeroCurve,
      Measure.map_const]
    simp
  have key : ∀ x : ℝ, 0 < x → (virtualLaw zeroCurve).real (Iio x) = 1 := fun x hx => by
    rw [hmap]; simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, hx]
  exact ⟨key _ (by norm_num), key _ (by norm_num), by rw [key _ (by norm_num)]; ring⟩

/-- **Rejected at the other maximizer.** With `q = 1/2`, `v = 0` the slope hypothesis fails and the
formula's value `2 - 1 + 1/2 = 3/2` is not the integral. -/
example : ¬ (∀ u ∈ Ioo 0 (1 / 2 : ℝ), 1 ≤ rightSlope zeroCurve u) ∧
    (∫ x in (1 : ℝ)..2, (virtualLaw zeroCurve).real (Iio x)) ≠ 2 - 1 + 1 / 2 - 0 * (1 / 2) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h (1 / 4) ⟨by norm_num, by norm_num⟩
    rw [rightSlope_zeroCurve] at this; norm_num at this
  · rw [integral_zeroCurve 0]; norm_num

/-! ### Axioms -/

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.integral_tri' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_tri

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.virtualCDF_tri_three_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms virtualCDF_tri_three_halves

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.integral_half_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_half_ne

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.integral_tri_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_tri_three

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.tent_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tent_endpoint

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.0.MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff.integral_zeroCurve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_zeroCurve

end MathlibExtTest.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff
