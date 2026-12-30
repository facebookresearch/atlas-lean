/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Centered maximal average of an inverse radial power

For $0<\alpha<n$, the centered maximal function of $f(y)=|y|^{-\alpha}$ on $\mathbb R^n$ is a
finite positive constant times $|x|^{-\alpha}$ at every $x\ne0$.

## Main results

* `MathlibExt.MeasureTheory.exists_iSup_laverage_ball_eq_mul_rpow_neg_norm`: for $0<\alpha<n$, the
  centered maximal function of $|y|^{-\alpha}$ is $C(n,\alpha)|x|^{-\alpha}$, with
  $0<C(n,\alpha)<\infty$, for $x\ne0$.

## Implementation notes

The statement takes every real function `f` on `EuclideanSpace ℝ (Fin n)` with `f y = ‖y‖ ^ (-α)`
for `y ≠ 0`, and the constant is chosen before `f` and `x`. The averages are taken in $[0,\infty]$,
as the averages `⨍⁻ y in Metric.ball x r, ‖f y‖ₑ`, and the centered maximal function is their
supremum over $r>0$, written inline. The proof reduces to a fixed unit vector by dilations and a
reflection.

## References

* [Kinnunen, *Real Analysis* (§2.2, Example 2.8, p. 38; Lemma 2.7(3), (5),
  pp. 37–38)][kinnunen2026real] (not read; unverified).
-/

public section

open MeasureTheory Metric ENNReal
open scoped Pointwise

namespace MathlibExt.MeasureTheory

/-- **Centered maximal average of an inverse radial power.** Let $n\ge1$ and $0<\alpha<n$. On
$\mathbb R^n\setminus\{0\}$ put $f(y)=|y|^{-\alpha}$; its value at the single missing point does not
affect any ball integral. For $x\in\mathbb R^n$, let $B(x,r)$ be the open Euclidean ball with
center $x$ and radius $r>0$. With $|B|$ denoting Lebesgue volume, the centered maximal function is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

There is a finite positive constant $C(n,\alpha)$, independent of $x$, such that

$$
Mf(x)=C(n,\alpha)|x|^{-\alpha}\qquad (x\ne0).
$$

Source: [Kinnunen, *Real Analysis* (§2.2, Example 2.8, p. 38; Lemma 2.7(3), (5),
pp. 37–38)][kinnunen2026real] (not read; unverified). -/
theorem exists_iSup_laverage_ball_eq_mul_rpow_neg_norm {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (hαn : α < n) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y, y ≠ 0 → f y = ‖y‖ ^ (-α)) →
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖f y‖ₑ =
            C * ENNReal.ofReal (‖x‖ ^ (-α)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hαn' : -α ≤ 0 := neg_nonpos.mpr hα.le
  -- the integrand, with the value `0` at the origin
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ (-α))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
  -- scaling of ball integrals
  have hscale : ∀ t : ℝ, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ∫⁻ y in ball (t • x) (t * r), g y =
        ENNReal.ofReal (t ^ n) * (ENNReal.ofReal (t ^ (-α)) * ∫⁻ y in ball x r, g y) := by
    intro t ht x r
    have hpre : (fun z => t • z) ⁻¹' ball (t • x) (t * r) = ball x r := by
      ext z
      simp only [Set.mem_preimage, mem_ball, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_lt_mul_iff_right₀ ht
    have h1 : ∫⁻ y in ball (t • x) (t * r), g y ∂(Measure.map (fun z => t • z) volume) =
        ∫⁻ z in ball x r, g (t • z) := by
      rw [setLIntegral_map measurableSet_ball hg_meas (measurable_const_smul t), hpre]
    rw [Measure.map_addHaar_smul volume ht.ne', Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul, hfin] at h1
    have h2 : ∫⁻ z in ball x r, g (t • z) = ENNReal.ofReal (t ^ (-α)) * ∫⁻ z in ball x r, g z := by
      rw [← lintegral_const_mul _ hg_meas]
      refine lintegral_congr fun z => ?_
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        Real.mul_rpow ht.le (norm_nonneg z)]
      exact ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)
    rw [← h2, ← h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht.le n),
      abs_of_pos (inv_pos.mpr (pow_pos ht n)), mul_inv_cancel₀ (pow_pos ht n).ne',
      ENNReal.ofReal_one, one_mul]
  -- scaling of ball averages
  have hscaleAvg : ∀ t : ℝ, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ⨍⁻ y in ball (t • x) (t * r), g y =
        ENNReal.ofReal (t ^ (-α)) * ⨍⁻ y in ball x r, g y := by
    intro t ht x r
    have hball : ball (t • x) (t * r) = t • ball x r := by
      rw [smul_ball ht.ne', Real.norm_eq_abs, abs_of_pos ht]
    have hvol : volume (ball (t • x) (t * r)) = ENNReal.ofReal (t ^ n) * volume (ball x r) := by
      rw [hball, Measure.addHaar_smul, hfin, abs_of_pos (pow_pos ht n)]
    rw [setLAverage_eq, setLAverage_eq, hscale t ht, hvol,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos ht n)).ne' ofReal_ne_top,
      mul_div_assoc]
  -- rotation invariance of ball averages
  have hrot : ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ⨍⁻ y in ball (Q x) r, g y = ⨍⁻ y in ball x r, g y := by
    intro Q x r
    have hint : ∫⁻ y in ball (Q x) r, g y = ∫⁻ y in ball x r, g y := by
      rw [← Q.measurePreserving.setLIntegral_comp_preimage_emb
        Q.toHomeomorph.measurableEmbedding g (ball (Q x) r)]
      rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_apply_apply]
      refine lintegral_congr fun z => ?_
      simp only [g, LinearIsometryEquiv.norm_map]
    rw [setLAverage_eq, setLAverage_eq, hint, Measure.addHaar_ball_center volume (Q x),
      Measure.addHaar_ball_center volume x]
  -- a unit vector and the constant
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨⨆ (s : ℝ) (_ : 0 < s), ⨍⁻ y in ball e s, g y, ?_, ?_, ?_⟩
  · -- positivity
    refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (1 : ℝ) one_pos le_rfl)
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos (-α))) ?_
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl (measure_ball_pos volume e one_pos).ne')
      (Or.inl measure_ball_lt_top.ne), ← setLIntegral_const]
    refine setLIntegral_mono hg_meas fun y hy => ?_
    rw [mem_ball, dist_eq_norm] at hy
    have hy0 : 0 < ‖y‖ := by
      rcases eq_or_ne y 0 with rfl | h
      · rw [zero_sub, norm_neg, he] at hy; exact absurd hy (lt_irrefl 1)
      · exact norm_pos_iff.mpr h
    have hy2 : ‖y‖ ≤ 2 := by
      have := norm_le_insert' y e
      calc ‖y‖ ≤ ‖e‖ + ‖y - e‖ := by
            calc ‖y‖ = ‖e + (y - e)‖ := by rw [add_sub_cancel]
              _ ≤ ‖e‖ + ‖y - e‖ := norm_add_le _ _
        _ ≤ 2 := by rw [he]; linarith
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy0 hy2 hαn')
  · -- finiteness
    set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hω
    have hω0 : ω ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
    have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
    have hI : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y < ∞ := by
      have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))
          (ball 0 1) volume := by
        refine integrableOn_ball_of_norm_le_rpow (C := 1) (by rw [hfin]; exact hn)
          (by rw [hfin]; exact hαn) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
        exact Filter.Eventually.of_forall fun y => by
          rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      exact hint.lintegral_lt_top
    set K₁ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ (-α))
    set K₂ : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * (3 / 2) ^ (-α)) *
      (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y) * ω⁻¹
    refine lt_of_le_of_lt (iSup₂_le fun s hs => ?_ : _ ≤ K₁ + K₂) ?_
    · rw [setLAverage_eq]
      refine ENNReal.div_le_of_le_mul ?_
      rcases le_or_gt s (1 / 2) with hs2 | hs2
      · -- small radii: the integrand is at most `(1/2)^(-α)` on `B(e,s)`
        refine le_trans ?_ (mul_le_mul_left (le_self_add : K₁ ≤ K₁ + K₂) _)
        rw [← setLIntegral_const]
        refine setLIntegral_mono measurable_const fun y hy => ?_
        rw [mem_ball, dist_eq_norm] at hy
        have h1 : (1 / 2 : ℝ) ≤ ‖y‖ := by
          have h3 : ‖e‖ ≤ ‖y‖ + ‖y - e‖ := by
            calc ‖e‖ = ‖y - (y - e)‖ := by congr 1; abel
              _ ≤ ‖y‖ + ‖y - e‖ := norm_sub_le _ _
          rw [he] at h3; linarith
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hαn')
      · -- large radii: compare with the ball `B(0, 3s)`
        refine le_trans ?_ (mul_le_mul_left (le_add_self : K₂ ≤ K₁ + K₂) _)
        have hsub : ball e s ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * s) := by
          intro y hy
          rw [mem_ball, dist_eq_norm] at hy
          rw [mem_ball, dist_zero_right]
          calc ‖y‖ = ‖e + (y - e)‖ := by rw [add_sub_cancel]
            _ ≤ ‖e‖ + ‖y - e‖ := norm_add_le _ _
            _ < 3 * s := by rw [he]; linarith
        have h3s : (0 : ℝ) < 3 * s := by linarith
        have hbig := hscale (3 * s) h3s 0 1
        rw [smul_zero, mul_one] at hbig
        have hD : (0 : ℝ) ≤ 3 ^ n * (3 / 2) ^ (-α) := by positivity
        calc ∫⁻ y in ball e s, g y
            ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * s), g y := lintegral_mono_set hsub
          _ = ENNReal.ofReal ((3 * s) ^ n) * (ENNReal.ofReal ((3 * s) ^ (-α)) *
                ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y) := hbig
          _ = ENNReal.ofReal ((3 * s) ^ n * (3 * s) ^ (-α)) *
                ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y := by
              rw [ENNReal.ofReal_mul (pow_nonneg h3s.le n), mul_assoc]
          _ ≤ ENNReal.ofReal (3 ^ n * (3 / 2) ^ (-α) * s ^ n) *
                ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have h4 : (3 * s) ^ (-α) ≤ (3 / 2 : ℝ) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hαn'
              have h5 : (0 : ℝ) ≤ 3 ^ n * s ^ n := by positivity
              calc (3 * s) ^ n * (3 * s) ^ (-α) = (3 ^ n * s ^ n) * (3 * s) ^ (-α) := by
                    rw [mul_pow]
                _ ≤ (3 ^ n * s ^ n) * (3 / 2) ^ (-α) := mul_le_mul_of_nonneg_left h4 h5
                _ = 3 ^ n * (3 / 2) ^ (-α) * s ^ n := by ring
          _ = K₂ * volume (ball e s) := by
              rw [Measure.addHaar_ball_of_pos volume e hs, hfin, ← hω,
                ENNReal.ofReal_mul hD]
              calc ENNReal.ofReal (3 ^ n * (3 / 2) ^ (-α)) * ENNReal.ofReal (s ^ n) *
                    ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y
                  = ENNReal.ofReal (3 ^ n * (3 / 2) ^ (-α)) *
                      (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y) *
                      ENNReal.ofReal (s ^ n) * (ω⁻¹ * ω) := by
                    rw [ENNReal.inv_mul_cancel hω0 hωtop, mul_one]; ring
                _ = K₂ * (ENNReal.ofReal (s ^ n) * ω) := by ring
    · exact ENNReal.add_lt_top.mpr ⟨ofReal_lt_top, ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ofReal_lt_top hI) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hω0))⟩
  · -- the formula
    intro f hf x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hred : ∀ r : ℝ, ⨍⁻ y in ball x r, ‖f y‖ₑ = ⨍⁻ y in ball x r, g y := by
      intro r
      refine laverage_congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with y hy
      rw [hf y hy, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg y) _)]
    set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x with hu_def
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    have hxu : x = ‖x‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    set Q := Submodule.reflection (ℝ ∙ (u - e))ᗮ with hQ_def
    have hQ : Q u = e := Submodule.reflection_sub (by rw [hu, he])
    have hAx : ∀ r : ℝ, ⨍⁻ y in ball x r, g y =
        ENNReal.ofReal (‖x‖ ^ (-α)) * ⨍⁻ y in ball e (r / ‖x‖), g y := by
      intro r
      have hr : r = ‖x‖ * (r / ‖x‖) := (mul_div_cancel₀ r hx0.ne').symm
      calc ⨍⁻ y in ball x r, g y = ⨍⁻ y in ball (‖x‖ • u) (‖x‖ * (r / ‖x‖)), g y := by
            rw [← hr, ← hxu]
        _ = ENNReal.ofReal (‖x‖ ^ (-α)) * ⨍⁻ y in ball u (r / ‖x‖), g y :=
            hscaleAvg ‖x‖ hx0 u (r / ‖x‖)
        _ = ENNReal.ofReal (‖x‖ ^ (-α)) * ⨍⁻ y in ball e (r / ‖x‖), g y := by
            rw [← hrot Q u (r / ‖x‖), hQ]
    simp only [hred, hAx]
    have hre : ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball e (r / ‖x‖), g y =
        ⨆ (s : ℝ) (_ : 0 < s), ⨍⁻ y in ball e s, g y := by
      refine le_antisymm (iSup₂_le fun r hr => le_iSup₂_of_le (r / ‖x‖) (div_pos hr hx0) le_rfl)
        (iSup₂_le fun s hs => le_iSup₂_of_le (s * ‖x‖) (mul_pos hs hx0) ?_)
      rw [mul_div_cancel_right₀ s hx0.ne']
    rw [mul_comm, ← hre]
    simp_rw [ENNReal.mul_iSup]

end MathlibExt.MeasureTheory
