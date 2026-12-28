/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.CenteredMaximalAverages

open MeasureTheory
open scoped ENNReal
open WantedExt.Analysis.CenteredMaximalAveragesWanted

namespace MathlibExtTest.Analysis.HarmonicAnalysis.CenteredMaximalAverages

-- Constant `f = c` satisfies the pointwise `essSup` bound, `MemLp ∞`, and `eLpNorm` bound.
example (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun _ => c
    let Mf : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x =>
      ⨆ (r : ℝ) (_ : 0 < r),
        (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume
    (∀ x, Mf x ≤ essSup (fun y => ‖f y‖ₑ) volume) ∧
      MemLp (fun x => (Mf x).toReal) ∞ volume ∧
      eLpNorm (fun x => (Mf x).toReal) ∞ volume ≤ eLpNorm f ∞ volume :=
  centeredMaximalAverages_le_essSup n hn (fun _ => c)
    (locallyIntegrable_const c) (memLp_top_const c)

-- Zero function satisfies the bound cleanly (`n = 1` boundary dimension).
example :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 0
    let Mf : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x =>
      ⨆ (r : ℝ) (_ : 0 < r),
        (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume
    ∀ x, Mf x = 0 := by
  intro f Mf x
  have h := (centeredMaximalAverages_le_essSup 1 le_rfl f
    (locallyIntegrable_const 0) (memLp_top_const 0)).1 x
  have hzero : essSup (fun y : EuclideanSpace ℝ (Fin 1) => ‖f y‖ₑ) volume = 0 := by
    simp [f]
  exact le_antisymm (h.trans_eq hzero) zero_le

-- Sharpness on a constant function `f = 3`: `Mf x` equals `3 = ‖f‖_∞`.
example (x : EuclideanSpace ℝ (Fin 1)) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => (3 : ℝ)
    let Mf : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun z =>
      ⨆ (r : ℝ) (_ : 0 < r),
        (volume (WithLp.ofLp '' Metric.ball z r))⁻¹ *
          ∫⁻ y in Metric.ball z r, ‖f y‖ₑ ∂volume
    Mf x = 3 := by
  intro f Mf
  have hle : Mf x ≤ 3 := by
    have h := (centeredMaximalAverages_le_essSup 1 le_rfl f
      (locallyIntegrable_const 3) (memLp_top_const 3)).1 x
    have hess : essSup (fun y : EuclideanSpace ℝ (Fin 1) => ‖f y‖ₑ) volume ≤ 3 := by
      refine essSup_le_of_ae_le _ (ae_of_all _ fun _ => ?_)
      simp [f, Real.eNorm_eq_ofReal]
    exact h.trans hess
  have hge : (3 : ℝ≥0∞) ≤ Mf x := by
    refine le_iSup₂_of_le (1 : ℝ) (by norm_num) ?_
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
    have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        (WithLp.ofLp '' Metric.ball x 1) = Metric.ball x 1 := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ => by
        have : z = y := WithLp.ofLp_injective 2 hzy
        exact this ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    have hvol : volume (WithLp.ofLp '' Metric.ball x 1) = volume (Metric.ball x 1) := by
      have hemb := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
      rw [← hmp.measure_preimage_emb hemb, hpre]
    have hpos : volume (Metric.ball x 1) ≠ 0 :=
      (Metric.measure_ball_pos volume x (by norm_num)).ne'
    have htop : volume (Metric.ball x 1) ≠ ⊤ := measure_ball_lt_top.ne
    rw [hvol]
    have hconst : ∫⁻ y in Metric.ball x 1, ‖f y‖ₑ ∂volume =
        3 * volume (Metric.ball x 1) := by
      simp [f, Real.eNorm_eq_ofReal]
    rw [hconst, mul_left_comm, ENNReal.inv_mul_cancel hpos htop, mul_one]
  exact le_antisymm hle hge

end MathlibExtTest.Analysis.HarmonicAnalysis.CenteredMaximalAverages
