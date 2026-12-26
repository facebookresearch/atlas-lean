/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.RootSites
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Spherical area per sheet

For `P` the normalized power, `2 * P - 1` has spherical density `speed²`. This is also
the rational factor's density away from its poles. A change of variables bounds the
integral of `speed²` on each injective sheet.
-/

noncomputable section
namespace AlternatingValence

open MeasureTheory Set Filter Metric Topology
open scoped Real

/-- For `P` the normalized power, the one-ring speed `‖P′‖ / (‖P‖² + ‖P - 1‖²)`. -/
@[expose] public def speed (j m : ℕ) (z : ℂ) : ℝ :=
  ‖deriv (power j m) z‖ / (‖power j m z‖ ^ 2 + ‖power j m z - 1‖ ^ 2)

private lemma radial_integral : (∫ x in Ioi (0 : ℝ), x * (1 / (1 + x ^ 2) ^ 2)) = 1 / 2 := by
  let g (x : ℝ) := (-1 / 2 : ℝ) / (1 + x ^ 2)
  have hd (x : ℝ) (_hx : x ∈ Ici (0 : ℝ)) : HasDerivAt g (x * (1 / (1 + x ^ 2) ^ 2)) x := by
    have hn : 1 + x ^ 2 ≠ 0 := by positivity
    convert (hasDerivAt_const x (-1 / 2 : ℝ)).div
      (((hasDerivAt_id' x).pow 2).const_add 1) hn using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  have ht : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx => by
    have := mem_Ioi.mp hx
    positivity) ht]
  norm_num [g]

private lemma plane_integral : (∫ z : ℂ, 1 / (1 + ‖z‖ ^ 2) ^ 2) = π := by
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun x : ℝ => 1 / (1 + x ^ 2) ^ 2)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul, radial_integral,
    Measure.real, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.coe_toReal, show (NNReal.pi : ℝ) = π by rfl, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma det_deriv (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  have he : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).toLinearMap =
      Algebra.lmul ℝ ℂ a := by
    apply LinearMap.ext
    intro z
    exact mul_comm z a
  rw [ContinuousLinearMap.det, he, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

private lemma sphere_integral {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : Differentiable ℂ f) (hi : InjOn f s) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2 * (1 / (1 + ‖f z‖ ^ 2) ^ 2)) s ∧
      (∫ z in s, ‖deriv f z‖ ^ 2 * (1 / (1 + ‖f z‖ ^ 2) ^ 2)) ≤ π := by
  let g (w : ℂ) := 1 / (1 + ‖w‖ ^ 2) ^ 2
  have hg : Integrable g := by
    by_contra hn
    exact Real.pi_ne_zero (plane_integral.symm.trans (integral_undef hn))
  let df (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hf (z : ℂ) (_ : z ∈ s) : HasFDerivWithinAt f (df z) s z :=
    ((hd z).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hint := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hi g).mp
    hg.integrableOn
  have hle : (∫ w in f '' s, g w) ≤ π := (setIntegral_le_integral hg
    (Eventually.of_forall fun w => by change 0 ≤ g w; unfold g; positivity)).trans_eq plane_integral
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi g] at hle
  simpa only [df, det_deriv, smul_eq_mul, g] using And.intro hint hle

/-- The two squared moduli in the denominator of the speed sum to at least `1/2`. -/
public lemma denom_bound (w : ℂ) : 1 / 2 ≤ ‖w‖ ^ 2 + ‖w - 1‖ ^ 2 := by
  have h := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one, norm_sub_rev] at h
  nlinarith [sq_nonneg (‖w‖ - ‖w - 1‖), norm_nonneg w, norm_nonneg (w - 1)]

private lemma twice_sub_one (w : ℂ) :
    1 + ‖2 * w - 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + ‖w - 1‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    map_one, mul_one, Complex.mul_re]
  norm_num
  ring

/-- For positive `m`, the model density is integrable on every sheet of the `m`th
power of the `j`th coordinate and has integral at most `π` there. -/
public lemma sheet_integral (j k : ℕ) {m : ℕ} (hm : 0 < m) :
    IntegrableOn (fun z => speed j m z ^ 2) (sheet j m k) ∧
      (∫ z in sheet j m k, speed j m z ^ 2) ≤ π := by
  let f (z : ℂ) := 2 * power j m z - 1
  have hd (z : ℂ) : HasDerivAt f (2 * deriv (power j m) z) z :=
    (((power_analytic j m z).differentiableAt.hasDerivAt.const_mul 2).sub_const 1)
  have hi : InjOn f (sheet j m k) := by
    intro z hz w hw h
    exact power_inj j k hm hz hw (mul_left_cancel₀ (two_ne_zero' ℂ) (sub_left_inj.mp h))
  have he : (fun z => ‖deriv f z‖ ^ 2 * (1 / (1 + ‖f z‖ ^ 2) ^ 2)) =
      fun z => speed j m z ^ 2 := by
    funext z
    rw [(hd z).deriv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    unfold f speed
    rw [twice_sub_one, div_pow, mul_pow, mul_pow, ← mul_div_assoc, mul_one,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]
  have h := sphere_integral (measurableSet_sheet j m k) (fun z => (hd z).differentiableAt) hi
  rw [he] at h
  exact h

end AlternatingValence
