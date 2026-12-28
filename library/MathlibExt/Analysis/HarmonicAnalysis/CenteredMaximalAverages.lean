/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Essential supremum bound for centered maximal averages

Proves the pointwise essential supremum bound, `L∞` membership, and `L∞` contraction for the
untruncated centered Hardy–Littlewood maximal operator on `ℝⁿ` (`n ≥ 1`).

## Main results

* `WantedExt.Analysis.CenteredMaximalAveragesWanted.centeredMaximalAverages_le_essSup`:
  `Mf x ≤ essSup (‖f ·‖ₑ) volume` for all `x`, `MemLp (fun x => (Mf x).toReal) ∞ volume`,
  and `eLpNorm (fun x => (Mf x).toReal) ∞ volume ≤ eLpNorm f ∞ volume`.

## References

* [Juha Kinnunen, *Sobolev Spaces*, 2026, §5.1, Lemma 5.2, printed
  pp. 121–122][kinnunen2026sobolev] (not read; unverified).
* [Juha Kinnunen, *Real Analysis*, 2026, §2.2, Lemma 2.9, pp. 38–39][kinnunen2026real]
  (not read; unverified).
-/

namespace WantedExt.Analysis.CenteredMaximalAveragesWanted

open MeasureTheory Filter
open scoped ENNReal Topology

-- For a fixed radius `r > 0`, the unnormalized ball integral of `‖f ·‖ₑ` is lower
-- semicontinuous in the center `x`.
private lemma lowerSemicontinuous_setLIntegral_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume) (r : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) =>
      ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume) := by
  intro x a ha
  dsimp only at ha
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet] at ha
  have hlim : (fun y => (Metric.ball x r).indicator (fun z => ‖f z‖ₑ) y) ≤
      fun y =>
        liminf (fun x' => (Metric.ball x' r).indicator (fun z => ‖f z‖ₑ) y) (𝓝 x) := by
    intro y
    dsimp only
    by_cases hy : y ∈ Metric.ball x r
    · rw [Set.indicator_of_mem hy]
      have hopen : ∀ᶠ x' in 𝓝 x, y ∈ Metric.ball x' r := by
        have hcont : Continuous (fun x' : EuclideanSpace ℝ (Fin n) => dist y x') :=
          continuous_const.dist continuous_id
        exact hcont.continuousAt.eventually (Iio_mem_nhds (Metric.mem_ball.mp hy))
      have hev : ∀ᶠ x' in 𝓝 x,
          ‖f y‖ₑ ≤ (Metric.ball x' r).indicator (fun z => ‖f z‖ₑ) y := by
        filter_upwards [hopen] with x' hx'
        rw [Set.indicator_of_mem hx']
      exact le_liminf_of_le (by isBoundedDefault) hev
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hle : ∫⁻ y, (Metric.ball x r).indicator (fun z => ‖f z‖ₑ) y ∂volume ≤
      liminf
        (fun x' =>
          ∫⁻ y, (Metric.ball x' r).indicator (fun z => ‖f z‖ₑ) y ∂volume) (𝓝 x) := by
    calc ∫⁻ y, (Metric.ball x r).indicator (fun z => ‖f z‖ₑ) y ∂volume
        ≤ ∫⁻ y,
            liminf (fun x' => (Metric.ball x' r).indicator (fun z => ‖f z‖ₑ) y) (𝓝 x)
            ∂volume := lintegral_mono hlim
      _ ≤ liminf
            (fun x' => ∫⁻ y, (Metric.ball x' r).indicator (fun z => ‖f z‖ₑ) y ∂volume)
            (𝓝 x) :=
              lintegral_liminf_le' (fun _ => hf.indicator Metric.isOpen_ball.measurableSet)
  have hlt :
      a < liminf (fun x' => ∫⁻ y in Metric.ball x' r, ‖f y‖ₑ ∂volume) (𝓝 x) := by
    refine lt_of_lt_of_le ha ?_
    simpa only [lintegral_indicator Metric.isOpen_ball.measurableSet] using hle
  exact eventually_lt_of_lt_liminf hlt (by isBoundedDefault)

-- The Lebesgue volume of the coordinate image of a Euclidean ball equals its volume.
private lemma volume_image_ofLp_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (WithLp.ofLp '' Metric.ball x r) = volume (Metric.ball x r) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      (WithLp.ofLp '' Metric.ball x r) = Metric.ball x r := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => by
      have : z = y := WithLp.ofLp_injective 2 hzy
      exact this ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  have hemb := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  rw [← hmp.measure_preimage_emb hemb, hpre]

/-- **Essential supremum bound for centered maximal averages.** Let $n \ge 1$ and let
$f : \mathbb{R}^n \to \mathbb{R}$ be locally Lebesgue-integrable and belong to
$L^\infty(\mathbb{R}^n)$. With $B(x,r)$ the open Euclidean ball centered at $x$, define
$Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$ as a nonnegative extended real
number. Then $Mf(x)\le\|f\|_{L^\infty}$ for every $x\in\mathbb{R}^n$. In particular,
its real-valued realization belongs to $L^\infty(\mathbb{R}^n)$,
and $\|Mf\|_{L^\infty}\le\|f\|_{L^\infty}$.

Sources: [Juha Kinnunen, *Sobolev Spaces*, 2026, §5.1, Lemma 5.2,
printed pp. 121–122][kinnunen2026sobolev] (not read; unverified); and [Juha Kinnunen,
*Real Analysis*, 2026, §2.2, Lemma 2.9, pp. 38–39][kinnunen2026real] (not read; unverified). -/
theorem centeredMaximalAverages_le_essSup
    (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hlocal : LocallyIntegrable f volume) (hf : MemLp f ∞ volume) :
    let Mf : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x =>
      ⨆ (r : ℝ) (_ : 0 < r),
        (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume
    (∀ x, Mf x ≤ essSup (fun y => ‖f y‖ₑ) volume) ∧
      MemLp (fun x => (Mf x).toReal) ∞ volume ∧
      eLpNorm (fun x => (Mf x).toReal) ∞ volume ≤ eLpNorm f ∞ volume := by
  intro Mf
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpoint : ∀ x, Mf x ≤ essSup (fun y => ‖f y‖ₑ) volume := by
    intro x
    refine iSup₂_le fun r hr => ?_
    have hvol_eq : volume (WithLp.ofLp '' Metric.ball x r) = volume (Metric.ball x r) :=
      volume_image_ofLp_ball x r
    have hpos : volume (Metric.ball x r) ≠ 0 :=
      (Metric.measure_ball_pos volume x hr).ne'
    have htop : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hmono : ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume ≤
        ∫⁻ _ in Metric.ball x r, essSup (fun y => ‖f y‖ₑ) volume ∂volume :=
      lintegral_mono_ae (ae_restrict_of_ae ae_le_essSup)
    calc (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
            ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume
        = (volume (Metric.ball x r))⁻¹ *
            ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume := by
          rw [hvol_eq]
      _ ≤ (volume (Metric.ball x r))⁻¹ *
            ∫⁻ _ in Metric.ball x r, essSup (fun y => ‖f y‖ₑ) volume ∂volume :=
          mul_le_mul_right hmono _
      _ = (volume (Metric.ball x r))⁻¹ *
            (essSup (fun y => ‖f y‖ₑ) volume * volume (Metric.ball x r)) := by
          rw [setLIntegral_const]
      _ = essSup (fun y => ‖f y‖ₑ) volume := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hpos htop, mul_one]
  have hconst_vol : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      volume (WithLp.ofLp '' Metric.ball x r) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    intro x r
    rw [volume_image_ofLp_ball]
    have htrans : (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' Metric.ball x r =
        Metric.ball 0 r := by
      ext y
      simp [dist_eq_norm]
    rw [← htrans, measure_preimage_add]
  have hMf_lsc : LowerSemicontinuous Mf := by
    refine lowerSemicontinuous_iSup fun r => lowerSemicontinuous_iSup fun _ => ?_
    have hfun : (fun x => (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
        ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume) =
        fun x => (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume := by
      ext x
      rw [hconst_vol x r]
    rw [hfun]
    intro x a ha
    have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 := by
      by_cases hr : 0 < r
      · exact (Metric.measure_ball_pos volume 0 hr).ne'
      · push Not at hr
        simp [Metric.ball_eq_empty.mpr hr] at ha
    have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hinv_ne0 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr htop
    have hinv_netop : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr hpos
    have ha' : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) * a <
        ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume := by
      calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) * a
          < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) *
              ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
                ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume) :=
            ENNReal.mul_lt_mul_right hpos htop ha
        _ = ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]
    filter_upwards [lowerSemicontinuous_setLIntegral_ball
      hlocal.aestronglyMeasurable.eNorm r x _ ha'] with x' hx'
    calc a = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) * a) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      _ < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
            ∫⁻ y in Metric.ball x' r, ‖f y‖ₑ ∂volume :=
          ENNReal.mul_lt_mul_right hinv_ne0 hinv_netop hx'
  have hmeas : Measurable (fun x => (Mf x).toReal) :=
    ENNReal.measurable_toReal.comp hMf_lsc.measurable
  have heLp : eLpNorm (fun x => (Mf x).toReal) ∞ volume ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top hmeas.aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
    have hnorm : ‖(Mf x).toReal‖ₑ = ENNReal.ofReal (Mf x).toReal := by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    calc ‖(Mf x).toReal‖ₑ = ENNReal.ofReal (Mf x).toReal := hnorm
      _ ≤ Mf x := ENNReal.ofReal_toReal_le
      _ ≤ essSup (fun y => ‖f y‖ₑ) volume := hpoint x
  have hmem : MemLp (fun x => (Mf x).toReal) ∞ volume :=
    heLp.trans_lt hf
  exact ⟨hpoint, hmem, heLp⟩

end WantedExt.Analysis.CenteredMaximalAveragesWanted
