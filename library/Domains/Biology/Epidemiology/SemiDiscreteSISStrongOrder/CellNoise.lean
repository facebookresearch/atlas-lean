/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Average

/-!
# The Brownian noise over one grid cell

For a Brownian motion `B` with continuous paths, adapted with increments independent of the past
(`BM`), and a grid cell `[t, t + Δ]`, `Δ > 0`:

* `cellSup B t Δ` bounds `|B_u - B_t|` on the cell and is `O(√Δ)` in all moments, uniformly in
  `t` (`momentO_cellSup`);
* `cellInt B t Δ = ∫_t^{t+Δ} (B_u - B_t) du` is `O(Δ √Δ)` in all moments (`momentO_cellInt`),
  known at time `t + Δ` (`measurable_cellInt`) and orthogonal to every random variable known at
  time `t` that has all moments (`integral_mul_cellInt`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- `supAbs` of `s ↦ B_{t+s} - B_t` on `[0, Δ]`, which bounds `|B_u - B_t|` on `[t, t + Δ]` if the
path is continuous (`abs_increment_le`). -/
noncomputable def cellSup (B : ℝ≥0 → Ω → ℝ) (t Δ : ℝ≥0) : Ω → ℝ :=
  supAbs (fun s ω ↦ B (t + s) ω - B t ω) Δ

theorem cellSup_nonneg (B : ℝ≥0 → Ω → ℝ) (t Δ : ℝ≥0) (ω : Ω) : 0 ≤ cellSup B t Δ ω :=
  supAbs_nonneg _ _ _

omit [IsProbabilityMeasure P] in
private theorem continuous_shift (hB : BM P F B) (t : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ B (t + s) ω - B t ω :=
  ((hB.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const

omit [IsProbabilityMeasure P] in
private theorem measurable_cellSup (hB : BM P F B) (t Δ : ℝ≥0) : Measurable (cellSup B t Δ) :=
  measurable_supAbs (B := fun s ω ↦ B (t + s) ω - B t ω)
    (fun s ↦ (hB.measurable (t + s)).sub (hB.measurable t)) (continuous_shift hB t) Δ

omit [IsProbabilityMeasure P] in
theorem abs_increment_le (hB : BM P F B) {t Δ u : ℝ≥0} (h1 : t ≤ u) (h2 : u ≤ t + Δ) (ω : Ω) :
    |B u ω - B t ω| ≤ cellSup B t Δ ω := by
  have h := abs_le_supAbs (B := fun s ω ↦ B (t + s) ω - B t ω) (continuous_shift hB t ω)
    (s := u - t) (t := Δ) (tsub_le_iff_left.2 h2)
  simpa only [cellSup, add_tsub_cancel_of_le h1] using h

omit [IsProbabilityMeasure P] in
theorem momentO_cellSup (hB : BM P F B) :
    MomentO (fun x : {Δ : ℝ≥0 // 0 < Δ} × ℝ≥0 ↦ cellSup B x.2 x.1)
      (fun x ↦ Real.sqrt ((x.1 : ℝ≥0) : ℝ)) P := by
  refine ⟨fun x ↦ (measurable_cellSup hB _ _).aestronglyMeasurable, fun j ↦
    ⟨2 ^ (2 * j + 1) * gaussMoment j, mul_nonneg (by positivity) (gaussMoment_nonneg j),
      fun x ↦ ?_⟩⟩
  have h := integral_supAbs_pow_le (B := fun s ω ↦ B (x.2 + s) ω - B x.2 ω)
    (hB.brownian.shift x.2) (fun s ↦ (hB.measurable (x.2 + s)).sub (hB.measurable x.2))
    (continuous_shift hB x.2) j x.1.2
  rwa [pow_mul (Real.sqrt _), Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- `∫_t^{t+Δ} (B_u - B_t) du`. -/
noncomputable def cellInt (B : ℝ≥0 → Ω → ℝ) (t Δ : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (t : ℝ)..((t + Δ : ℝ≥0) : ℝ), (B u.toNNReal ω - B t ω)

theorem mem_cell {t Δ : ℝ≥0} {u : ℝ} (hu : u ∈ Set.Icc (t : ℝ) ((t + Δ : ℝ≥0) : ℝ)) :
    t ≤ u.toNNReal ∧ u.toNNReal ≤ t + Δ :=
  ⟨NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal u (t.coe_nonneg.trans hu.1)]; exact hu.1),
    Real.toNNReal_le_iff_le_coe.2 hu.2⟩

/-- `t ≤ t + Δ` in `ℝ`: `le_add_of_nonneg_right` with the cast of the sum written out. -/
theorem cell_le (t Δ : ℝ≥0) : (t : ℝ) ≤ ((t + Δ : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_add]
  exact le_add_of_nonneg_right Δ.coe_nonneg

/-- `(t + Δ) - t = Δ` in `ℝ`: `add_sub_cancel_left` with the cast of the sum written out. -/
theorem cell_length (t Δ : ℝ≥0) : ((t + Δ : ℝ≥0) : ℝ) - t = Δ := by
  rw [NNReal.coe_add]
  exact add_sub_cancel_left (t : ℝ) (Δ : ℝ)

omit [IsProbabilityMeasure P] in
private theorem abs_cellInt_le (hB : BM P F B) (t Δ : ℝ≥0) (ω : Ω) :
    |cellInt B t Δ ω| ≤ Δ * cellSup B t Δ ω := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t : ℝ))
    (b := ((t + Δ : ℝ≥0) : ℝ)) (C := cellSup B t Δ ω) (f := fun u ↦ B u.toNNReal ω - B t ω)
    (fun u hu ↦ by
      rw [Set.uIoc_of_le (cell_le t Δ)] at hu
      obtain ⟨h1, h2⟩ := mem_cell (Set.Ioc_subset_Icc_self hu)
      exact abs_increment_le hB h1 h2 ω)
  rw [cell_length, abs_of_nonneg Δ.coe_nonneg, mul_comm] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem continuous_path (hB : BM P F B) (ω : Ω) : Continuous fun u : ℝ ↦ B u.toNNReal ω :=
  (hB.cont ω).comp continuous_real_toNNReal

omit [IsProbabilityMeasure P] in
/-- For `B` as in `BM` and `Δ > 0`, `∫_t^{t+Δ} (B_u - B_t) du` is known at time `t + Δ`. -/
theorem measurable_cellInt (hB : BM P F B) (t : ℝ≥0) {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    Measurable[F (t + Δ)] (cellInt B t Δ) := by
  have hp := isProgressive_of_continuous hB.adapted hB.cont
  have h1 := ProbabilityTheory.IsProgressive.measurable_average_Icc hp (a := (t : ℝ))
    (b := ((t + Δ : ℝ≥0) : ℝ)) (T := t + Δ) le_rfl
  have h2 : Measurable[F (t + Δ)] (B t) :=
    (hB.adapted t).mono (F.mono (le_add_of_nonneg_right bot_le)) le_rfl
  have he : cellInt B t Δ = fun ω ↦ (Δ : ℝ) *
      (⨍ u in Set.Icc (t : ℝ) ((t + Δ : ℝ≥0) : ℝ), B u.toNNReal ω) - Δ * B t ω := by
    funext ω
    have hΔ' : (Δ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hΔ).ne'
    rw [cellInt, intervalIntegral.integral_sub ((continuous_path hB ω).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, cell_length,
      smul_eq_mul, setAverage_eq, intervalIntegral.integral_of_le (cell_le t Δ),
      integral_Icc_eq_integral_Ioc, Real.volume_real_Icc_of_le (cell_le t Δ), cell_length,
      smul_eq_mul, mul_inv_cancel_left₀ hΔ']
  rw [he]
  exact (h1.const_mul _).sub (h2.const_mul _)

omit [IsProbabilityMeasure P] in
theorem momentO_cellInt [IsProbabilityMeasure P] (hB : BM P F B) :
    MomentO (fun x : {Δ : ℝ≥0 // 0 < Δ} × ℝ≥0 ↦ cellInt B x.2 x.1)
      (fun x ↦ ((x.1 : ℝ≥0) : ℝ) * Real.sqrt ((x.1 : ℝ≥0) : ℝ)) P := by
  have h1 := (MomentO.of_deterministic (P := P)
    fun x : {Δ : ℝ≥0 // 0 < Δ} × ℝ≥0 ↦ ((x.1 : ℝ≥0) : ℝ)).mul (momentO_cellSup hB)
      (fun x ↦ NNReal.coe_pos.2 x.1.2) (fun x ↦ Real.sqrt_pos.2 (NNReal.coe_pos.2 x.1.2))
  refine h1.of_abs_le (fun x ↦ ((measurable_cellInt hB x.2 x.1.2).mono (F.le _)
    le_rfl).aestronglyMeasurable) fun x ↦ Eventually.of_forall fun ω ↦ ?_
  exact (abs_cellInt_le hB x.2 x.1 ω).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- For `B` as in `BM`, `s ≤ t` and an `F s`-measurable `X`, the Bochner integral of `X (B_t - B_s)`
is `0`. For an integrable `X` the product is integrable, by independence, and this says
`E [X (B_t - B_s)] = 0`. In general the product need not be integrable, and the Bochner integral of
a function that is not integrable is `0` by definition. -/
private theorem integral_mul_brownian_increment (hB : BM P F B) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → ℝ} (hX : Measurable[F s] X) : ∫ ω, X ω * (B t ω - B s ω) ∂P = 0 := by
  have hpre := hB.brownian.toIsPreBrownianReal
  have hind : IndepFun X (fun ω ↦ B t ω - B s ω) P := by
    apply (IndepFun_iff_Indep _ _ _).2
    exact indep_of_indep_of_le_left (hB.indep s t hst).symm hX.comap_le
  rw [hind.integral_fun_mul_eq_mul_integral (hX.mono (F.le _) le_rfl).aestronglyMeasurable
    ((hB.measurable t).sub (hB.measurable s)).aestronglyMeasurable,
    integral_sub (hpre.integrable_eval t) (hpre.integrable_eval s), hpre.integral_eval,
    hpre.integral_eval, sub_zero, mul_zero]

/-- **Orthogonality of the cell noise to the past.** For `B` as in `BM`, `Δ > 0` and an
`F t`-measurable `X` with all moments, `E [X ∫_t^{t+Δ} (B_u - B_t) du] = 0`. -/
theorem integral_mul_cellInt (hB : BM P F B) (t : ℝ≥0) {Δ : ℝ≥0} (hΔ : 0 < Δ) {X : Ω → ℝ}
    (hX : Measurable[F t] X) (hXm : AllMoments X P) :
    ∫ ω, X ω * cellInt B t Δ ω ∂P = 0 := by
  have hX' : Measurable X := hX.mono (F.le _) le_rfl
  have hD : AllMoments (cellSup B t Δ) P := (momentO_cellSup hB).allMoments (⟨Δ, hΔ⟩, t)
  have hBm : Measurable fun p : Ω × ℝ ↦ B p.2.toNNReal p.1 :=
    (ProbabilityTheory.IsProgressive.measurable_toNNReal
      (isProgressive_of_continuous hB.adapted hB.cont)).comp measurable_swap
  set ν := volume.restrict (Set.Ioc (t : ℝ) ((t + Δ : ℝ≥0) : ℝ)) with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (Function.uncurry fun ω u ↦ X ω * (B u.toNNReal ω - B t ω))
      (P.prod ν) := by
    refine ((hXm.mul hD).integrable.comp_fst ν).norm.mono' ?_ ?_
    · exact ((hX'.comp measurable_fst).mul (hBm.sub
        ((hB.measurable t).comp measurable_fst))).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      obtain ⟨h1, h2⟩ := mem_cell (Set.Ioc_subset_Icc_self hp)
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (abs_increment_le hB h1 h2 p.1).trans (le_abs_self _)
  have h1 : ∫ ω, X ω * cellInt B t Δ ω ∂P =
      ∫ ω, ∫ u, X ω * (B u.toNNReal ω - B t ω) ∂ν ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [cellInt]
    rw [intervalIntegral.integral_of_le (cell_le t Δ), ← integral_const_mul]
  rw [h1, integral_integral_swap hint]
  refine (setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioc fun u hu ↦ ?_).trans
    (by simp)
  exact integral_mul_brownian_increment hB (mem_cell (Set.Ioc_subset_Icc_self hu)).1 hX

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
