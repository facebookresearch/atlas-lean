/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.PCRObservabilityThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The threshold cycle in the PCR branching-process model

Comparison with the constant-probability process at a fixed early generation, followed by
geometrically summable deviations from the iterated mean map. When `K = (1 + v) ^ m`, the
rounding correction disappears and convergence in probability gives convergence in distribution.
At exact powers of `1 + v`, the one-cycle errors vanish almost surely at each fixed offset.
This extends convergence at the central cycle to convergence in distribution of the whole
trajectory, including the cycles before the threshold.
-/

namespace Domains.Biology.Biochemistry.PCRObservabilityThreshold

open MeasureTheory Filter Topology Set
open scoped ENNReal

private noncomputable def roundedCycle (v K : ℝ) : ℕ := ⌊Real.logb (1 + v) K⌋₊

private lemma roundedCycle_eventually_ge {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∀ᶠ K in atTop, n ≤ roundedCycle v K := by
  have ht := Real.tendsto_logb_atTop (b := 1 + v) (by linarith)
  filter_upwards [ht.eventually (eventually_ge_atTop (n : ℝ))] with K hK
  exact Nat.le_floor hK

private lemma roundedFactor_eq {v K : ℝ} (hv : 0 < v) (hK : 0 < K) :
    (1 + v) ^ ((roundedCycle v K : ℝ) - Real.logb (1 + v) K) =
      (1 + v) ^ roundedCycle v K / K := by
  have hb : 0 < 1 + v := by linarith
  have hb' : 1 + v ≠ 1 := by linarith
  rw [Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_logb hb hb' hK]

private lemma pow_roundedCycle_le {v K : ℝ} (hv : 0 < v) (hK : 1 ≤ K) :
    (1 + v) ^ roundedCycle v K ≤ K := by
  have hb : 1 < 1 + v := by linarith
  have hlog : 0 ≤ Real.logb (1 + v) K := Real.logb_nonneg hb hK
  have hf : (roundedCycle v K : ℝ) ≤ Real.logb (1 + v) K := Nat.floor_le hlog
  rw [← Real.rpow_natCast]
  calc (1 + v) ^ (roundedCycle v K : ℝ) ≤ (1 + v) ^ Real.logb (1 + v) K :=
        Real.rpow_le_rpow_of_exponent_le hb.le hf
    _ = K := Real.rpow_logb (by positivity) (ne_of_gt hb) (by linarith)

private lemma meanMap_nonnegative {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) : 0 ≤ meanMap v x := by
  unfold meanMap
  positivity

private lemma iterate_meanMap_nonnegative {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (meanMap v)^[n] x :=
  (show MapsTo (meanMap v) (Ici 0) (Ici 0) from fun _ h => meanMap_nonnegative hv h).iterate n hx

private lemma limitFunction_nonnegative {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ limitFunction v x :=
  ge_of_tendsto' (tendsto_limitFunction hv hx).2 fun n =>
    iterate_meanMap_nonnegative hv (by positivity) n

-- The functional equation reduces the approximation at any horizon to the quadratic error at
-- the initial point. No uniform convergence claim on an unbounded interval is needed.
private lemma iterate_sub_limitFunction_le {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (n : ℕ) :
    |(meanMap v)^[n] x - limitFunction v ((1 + v) ^ n * x)| ≤
      (1 + v) ^ n * (x ^ 2 / (1 + v)) := by
  have hH := limitFunction_bounds hv hx
  rw [limitFunction_pow_mul hv hx n]
  refine (abs_meanMap_iterate_sub_le hv hx (limitFunction_nonnegative hv hx) n).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hH.2)]
  exact mul_le_mul_of_nonneg_left (by linarith [hH.1]) (by positivity)

private lemma meanMap_measurable (v : ℝ) : Measurable (meanMap v) := by
  unfold meanMap
  fun_prop

private lemma meanMap_iterate_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ} (hv : 0 ≤ v) {X : Ω → ℝ} (hX : Integrable X μ)
    (hp : ∀ ω, 0 ≤ X ω) (n : ℕ) : Integrable (fun ω => (meanMap v)^[n] (X ω)) μ := by
  refine (hX.const_mul ((1 + v) ^ n)).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · have hM := ((meanMap_measurable v).iterate n).comp_aemeasurable hX.aemeasurable
    exact hM.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (iterate_meanMap_nonnegative hv (hp ω) n)]
    simpa only [meanMap_iterate_zero, sub_zero,
      abs_of_nonneg (iterate_meanMap_nonnegative hv (hp ω) n), abs_of_nonneg (hp ω)] using
        (abs_meanMap_iterate_sub_le hv (hp ω) (le_refl 0) n)

-- An L¹ estimate on each centered increment controls the distance to a deterministic
-- mean-map trajectory begun at generation `start`. Its normalized error is a geometric tail.
private lemma meanMap_shadow_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v q A : ℝ} (hv : 0 ≤ v) (hq : q < 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Integrable (X j) μ) (hpos : ∀ j ω, 0 ≤ X j ω)
    (hnoise : ∀ j, (∫ ω, |X (j + 1) ω - meanMap v (X j ω)| ∂μ) ≤
      A * (1 + v) ^ (j + 1) * q ^ j) (start n : ℕ) :
    (∫ ω, |X (start + n) ω - (meanMap v)^[n] (X start ω)| ∂μ) ≤
      A * (1 + v) ^ (start + n) * ((q ^ start - q ^ (start + n)) / (1 - q)) := by
  let b := 1 + v
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < 1 - q := sub_pos.mpr hq
  induction n with
  | zero => simp
  | succ n ih =>
    have hN := ((hX (start + n + 1)).sub
      (meanMap_iterate_integrable hv (hX (start + n)) (hpos (start + n)) 1)).abs
    have hD := ((hX (start + n)).sub
      (meanMap_iterate_integrable hv (hX start) (hpos start) n)).abs
    have hstep (ω : Ω) :
        |X (start + (n + 1)) ω - (meanMap v)^[n + 1] (X start ω)| ≤
          |X (start + n + 1) ω - meanMap v (X (start + n) ω)| +
            b * |X (start + n) ω - (meanMap v)^[n] (X start ω)| := by
      rw [Function.iterate_succ_apply']
      have hLips : |meanMap v (X (start + n) ω) - meanMap v ((meanMap v)^[n] (X start ω))| ≤
          b * |X (start + n) ω - (meanMap v)^[n] (X start ω)| := by
        simpa only [Function.iterate_one, pow_one] using
          abs_meanMap_iterate_sub_le hv (hpos (start + n) ω)
            (iterate_meanMap_nonnegative hv (hpos start ω) n) 1
      exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hLips)
    have hI := integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _)
      (hN.add (hD.const_mul b)) (ae_of_all μ hstep)
    simp only [Pi.add_apply, Pi.sub_apply, Function.iterate_one] at hI hN hD
    rw [integral_add hN (hD.const_mul b), integral_const_mul] at hI
    refine hI.trans ((add_le_add (hnoise (start + n))
      (mul_le_mul_of_nonneg_left ih hb.le)).trans_eq ?_)
    rw [← Nat.add_assoc]
    repeat rw [pow_succ _ (start + n)]
    dsimp [b]
    field_simp
    ring

open MathlibExt.Probability.SizeDependentSplitting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U : ℕ → ℕ → Ω → ℝ}

private lemma ae_uniform_ne (hU : IsUniformArray U μ) (v : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n j, U n j ω ≠ v := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro j
  have h : μ ((U n j) ⁻¹' {v}) = 0 := by
    rw [← Measure.map_apply (hU.measurable n j) (measurableSet_singleton v), hU.map_eq n j,
      Measure.restrict_apply (measurableSet_singleton v)]
    exact measure_mono_null inter_subset_left (by simp)
  exact ae_iff.mpr (by simpa only [preimage, mem_singleton_iff, not_not] using h)

private lemma replicationProb_tendsto (v : ℝ) (z : ℕ) :
    Tendsto (fun K : ℝ => replicationProb v K z) atTop (𝓝 v) := by
  have hz : Tendsto (fun K : ℝ => (z : ℝ) / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hd : Tendsto (fun K : ℝ => 1 + (z : ℝ) / K) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hz :
      Tendsto (fun K : ℝ => 1 + (z : ℝ) / K) atTop (𝓝 (1 + 0)))
  have he : (fun K : ℝ => v / (1 + (z : ℝ) / K)) =ᶠ[atTop]
      fun K => replicationProb v K z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    exact (replicationProb_eq_div v hK z).symm
  simpa only [div_one] using (tendsto_const_nhds.div hd one_ne_zero).congr' he

omit [MeasurableSpace Ω] in
private lemma moleculeCount_eventually_eq (v : ℝ) (z₀ h : ℕ) (ω : Ω)
    (hne : ∀ n j, U n j ω ≠ v) :
    ∀ᶠ K in atTop, moleculeCount v K U z₀ h ω = process (fun _ => v) U z₀ h ω := by
  induction h with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ h ih =>
    let z := process (fun _ => v) U z₀ h ω
    have htest (j : ℕ) : ∀ᶠ K in atTop, U h j ω ≤ replicationProb v K z ↔ U h j ω ≤ v := by
      rcases lt_or_gt_of_ne (hne h j) with hlt | hgt
      · filter_upwards [(replicationProb_tendsto v z).eventually (eventually_gt_nhds hlt)]
          with K hK
        simp only [hK.le, hlt.le]
      · filter_upwards [(replicationProb_tendsto v z).eventually (eventually_lt_nhds hgt)]
          with K hK
        simp only [not_le_of_gt hK, not_le_of_gt hgt]
    have htests : ∀ᶠ K in atTop,
        ∀ j ∈ Finset.range z, U h j ω ≤ replicationProb v K z ↔ U h j ω ≤ v :=
      (Finset.eventually_all _).2 fun j _ => htest j
    filter_upwards [ih, htests] with K hK hj
    change process (replicationProb v K) U z₀ (h + 1) ω =
      process (fun _ => v) U z₀ (h + 1) ω
    change process (replicationProb v K) U z₀ h ω = z at hK
    simp only [process, hK]
    change z + successes (replicationProb v K) U h z ω = z + successes (fun _ => v) U h z ω
    congr 1
    unfold successes
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right (hj j)

private lemma earlyError_tendsto (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 ≤ v) (z₀ h : ℕ)
    (hpop : ∀ (p : ℕ → ℝ) n, Integrable (fun ω => (process p U z₀ n ω : ℝ)) μ) :
    Tendsto (fun K : ℝ => ∫ ω, |(moleculeCount v K U z₀ h ω : ℝ) -
      process (fun _ => v) U z₀ h ω| ∂μ) atTop (𝓝 0) := by
  let Y : Ω → ℝ := fun ω => process (fun _ => v) U z₀ h ω
  let E (K : ℝ) (ω : Ω) := |(moleculeCount v K U z₀ h ω : ℝ) - Y ω|
  have hYm : Integrable Y μ := hpop _ h
  have hEm (K : ℝ) : Integrable (E K) μ := ((hpop (replicationProb v K) h).sub hYm).abs
  have hbound : ∀ᶠ K : ℝ in atTop, ∀ᵐ ω ∂μ, ‖E K ω‖ ≤ Y ω := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    refine ae_of_all μ fun ω => ?_
    have hl : (moleculeCount v K U z₀ h ω : ℝ) ≤ Y ω := by
      change (moleculeCount v K U z₀ h ω : ℝ) ≤ (process (fun _ => v) U z₀ h ω : ℝ)
      exact_mod_cast moleculeCount_le_linear (U := U) hv hK z₀ h ω
    have hzero : (0 : ℝ) ≤ moleculeCount v K U z₀ h ω := by positivity
    rw [Real.norm_eq_abs, abs_abs]
    change |(moleculeCount v K U z₀ h ω : ℝ) - Y ω| ≤ Y ω
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun K : ℝ => E K ω) atTop (𝓝 0) :=
    (ae_uniform_ne hU v).mono fun ω hω => by
      have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop] fun K => E K ω := by
        filter_upwards [moleculeCount_eventually_eq v z₀ h ω hω] with K hK
        simp only [E, Y, hK, sub_self, abs_zero]
      exact tendsto_const_nhds.congr' he
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence Y
      (Eventually.of_forall fun K => (hEm K).aestronglyMeasurable) hbound hYm hlim)

private lemma roundedModel_error_le {v K a c B W : ℝ} (hv : 0 < v) (hK : 1 ≤ K)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hB : c ≤ B) (hW : 0 ≤ W)
    {start : ℕ} (hs : start ≤ roundedCycle v K) :
    |(meanMap v)^[roundedCycle v K - start] (a / K) -
        limitFunction v (W * ((1 + v) ^ roundedCycle v K / K))| ≤
      |a - c| + B ^ 2 / K + |c / (1 + v) ^ start - W| := by
  let b := 1 + v
  let n := roundedCycle v K
  let m := n - start
  let r := b ^ n / K
  have hK0 : 0 < K := by linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hpow : b ^ n ≤ K := pow_roundedCycle_le hv hK
  have hr1 : r ≤ 1 := (div_le_iff₀ hK0).2 (by simpa only [one_mul] using hpow)
  have hm : b ^ m ≤ K :=
    (pow_le_pow_right₀ hb.le (Nat.sub_le n start)).trans hpow
  have hpn : b ^ m * b ^ start = b ^ n := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hscale : b ^ m * (c / K) = (c / b ^ start) * r := by
    dsimp [r]
    rw [← hpn]
    field_simp [pow_ne_zero _ (zero_lt_one.trans hb).ne']
  have hleft : |(meanMap v)^[m] (a / K) - (meanMap v)^[m] (c / K)| ≤ |a - c| := by
    calc
      _ ≤ b ^ m * |a / K - c / K| :=
        abs_meanMap_iterate_sub_le hv.le (by positivity) (by positivity) m
      _ = (b ^ m / K) * |a - c| := by
        rw [← sub_div, abs_div, abs_of_pos hK0]
        ring
      _ ≤ _ := by
        have hle : b ^ m / K ≤ 1 := (div_le_iff₀ hK0).2 (by simpa only [one_mul] using hm)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (abs_nonneg (a - c))
  have hmiddle : |(meanMap v)^[m] (c / K) - limitFunction v ((c / b ^ start) * r)| ≤ B ^ 2 / K := by
    rw [← hscale]
    calc
      _ ≤ b ^ m * ((c / K) ^ 2 / b) := iterate_sub_limitFunction_le hv.le (by positivity) m
      _ ≤ K * ((c / K) ^ 2 / b) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (c ^ 2 / K) / b := by field_simp
      _ ≤ c ^ 2 / K := div_le_self (by positivity) hb.le
      _ ≤ B ^ 2 / K := div_le_div_of_nonneg_right (by gcongr) hK0.le
  have hright : |limitFunction v ((c / b ^ start) * r) - limitFunction v (W * r)| ≤
      |c / b ^ start - W| := by
    calc
      _ ≤ |(c / b ^ start) * r - W * r| :=
        abs_limitFunction_sub_le hv.le (by positivity) (mul_nonneg hW hr0)
      _ = |c / b ^ start - W| * r := by rw [← sub_mul, abs_mul, abs_of_nonneg hr0]
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
  change |(meanMap v)^[m] (a / K) - limitFunction v (W * r)| ≤ _
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hleft hmiddle)) hright)

private lemma measureReal_abs_le_of_integral {F G : Ω → ℝ} [IsFiniteMeasure μ]
    (hf : Integrable G μ) (hg : 0 ≤ᵐ[μ] G) (hle : ∀ᵐ ω ∂μ, |F ω| ≤ G ω)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |F ω|} ≤ (∫ ω, G ω ∂μ) / ε := by
  have hm : μ {ω | ε ≤ |F ω|} ≤ μ {ω | ε ≤ G ω} :=
    measure_mono_ae (hle.mono fun ω hω hF => le_trans hF hω)
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hm)
  apply (le_div_iff₀ hε).2
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hg hf ε

-- Split at a fixed generation, use the mean-map estimate for the remaining generations, and
-- then let the chosen starting generation grow. This avoids taking a random generation index.
private lemma roundedCycle_from_bounds [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (z₀ : ℕ)
    (hpop : ∀ (p : ℕ → ℝ) n, Integrable (fun ω => (process p U z₀ n ω : ℝ)) μ)
    (hcount : ∀ j ω, process (fun _ => v) U z₀ j ω ≤ 2 ^ j * z₀)
    (hWint : Integrable (linearLimit v U z₀) μ)
    (hWpos : 0 ≤ᵐ[μ] linearLimit v U z₀)
    (hlinear : Tendsto (fun j : ℕ => ∫ ω, |(process (fun _ => v) U z₀ j ω : ℝ) /
      (1 + v) ^ j - linearLimit v U z₀ ω| ∂μ) atTop (𝓝 0))
    {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hnoise : ∀ {K : ℝ}, 0 < K → ∀ j : ℕ,
      (∫ ω, |density v K U z₀ (j + 1) ω - meanMap v (density v K U z₀ j ω)| ∂μ) ≤
        (A / K) * (1 + v) ^ (j + 1) * q ^ j) :
    TendstoInMeasure μ (fun K : ℝ => fun ω =>
      density v K U z₀ (roundedCycle v K) ω -
        limitFunction v (linearLimit v U z₀ ω *
          (1 + v) ^ ((roundedCycle v K : ℝ) - Real.logb (1 + v) K))) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  apply tendsto_order.2
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  let θ := ε * δ / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθeq : 4 * θ = ε * δ := by dsimp [θ]; ring
  have hqt : Tendsto (fun j : ℕ => A * (q ^ j / (1 - q))) atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).div_const (1 - q)).const_mul A)
  obtain ⟨start, hqn, hLn⟩ :=
    (((tendsto_order.1 hqt).2 θ hθ).and ((tendsto_order.1 hlinear).2 θ hθ)).exists
  let B : ℝ := 2 ^ start * z₀
  have hdet : Tendsto (fun K : ℝ => B ^ 2 / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hearly := earlyError_tendsto hU hv.le z₀ start hpop
  filter_upwards [eventually_ge_atTop (1 : ℝ), roundedCycle_eventually_ge hv start,
    (tendsto_order.1 hearly).2 θ hθ, (tendsto_order.1 hdet).2 θ hθ] with K hK hs he hB
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let b := 1 + v
  let n := roundedCycle v K
  let m := n - start
  let X (j : ℕ) := density v K U z₀ j
  let Z : Ω → ℝ := fun ω => moleculeCount v K U z₀ start ω
  let Y : Ω → ℝ := fun ω => process (fun _ => v) U z₀ start ω
  let W := linearLimit v U z₀
  have hnm : start + m = n := Nat.add_sub_of_le hs
  have hpos (j : ℕ) (ω : Ω) : 0 ≤ X j ω := by
    change 0 ≤ (moleculeCount v K U z₀ j ω : ℝ) / K
    positivity
  have hXi (j : ℕ) : Integrable (X j) μ := (hpop (replicationProb v K) j).div_const K
  have hZi : Integrable Z μ := hpop _ start
  have hYi : Integrable Y μ := hpop _ start
  let E : Ω → ℝ := fun ω => |X n ω - (meanMap v)^[m] (X start ω)|
  let T : Ω → ℝ := fun ω => |Z ω - Y ω|
  let L : Ω → ℝ := fun ω => |Y ω / b ^ start - W ω|
  let d := B ^ 2 / K
  let G : Ω → ℝ := fun ω => E ω + T ω + d + L ω
  have hEi : Integrable E μ := ((hXi n).sub (meanMap_iterate_integrable hv.le (hXi start)
    (hpos start) m)).abs
  have hTi : Integrable T μ := (hZi.sub hYi).abs
  have hLi : Integrable L μ := ((hYi.div_const (b ^ start)).sub hWint).abs
  have hdi : Integrable (fun _ : Ω => d) μ := integrable_const d
  have hGi : Integrable G μ := ((hEi.add hTi).add hdi).add hLi
  have hGn : 0 ≤ᵐ[μ] G := ae_of_all μ fun ω => by dsimp [G, E, T, d, L]; positivity
  have hE : (∫ ω, E ω ∂μ) < θ := by
    have he' := meanMap_shadow_bound hv.le hq1 X hXi hpos
      (hnoise hK0) start m
    have hpow : b ^ n / K ≤ 1 := (div_le_iff₀ hK0).2
      (by simpa only [one_mul] using pow_roundedCycle_le hv hK)
    have hin : (q ^ start - q ^ n) / (1 - q) ≤ q ^ start / (1 - q) :=
      div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq0 _)) (sub_nonneg.mpr hq1.le)
    calc
      _ ≤ (A / K) * b ^ n * ((q ^ start - q ^ n) / (1 - q)) := by
        simpa only [hnm] using he'
      _ ≤ (A / K) * b ^ n * (q ^ start / (1 - q)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
      _ = (b ^ n / K) * (A * (q ^ start / (1 - q))) := by ring
      _ ≤ A * (q ^ start / (1 - q)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (by positivity :
          0 ≤ A * (q ^ start / (1 - q)))
      _ < θ := hqn
  have hG : (∫ ω, G ω ∂μ) < ε * δ := by
    have hT : (∫ ω, T ω ∂μ) < θ := he
    have hL : (∫ ω, L ω ∂μ) < θ := hLn
    change (∫ ω, E ω + T ω + d + L ω ∂μ) < ε * δ
    have h₁ := integral_add ((hEi.add hTi).add hdi) hLi
    have h₂ := integral_add (hEi.add hTi) hdi
    have h₃ := integral_add hEi hTi
    simp only [Pi.add_apply] at h₁ h₂
    rw [h₁, h₂, h₃, integral_const, probReal_univ, one_smul]
    change d < θ at hB
    linarith
  have habs : ∀ᵐ ω ∂μ, |X n ω - limitFunction v
      (W ω * b ^ ((n : ℝ) - Real.logb b K))| ≤ G ω := hWpos.mono fun ω hw => by
    have hYB : Y ω ≤ B := by
      change (process (fun _ => v) U z₀ start ω : ℝ) ≤ (2 : ℝ) ^ start * (z₀ : ℝ)
      exact_mod_cast hcount start ω
    have hZ : 0 ≤ Z ω := by dsimp [Z]; positivity
    have hY : 0 ≤ Y ω := by dsimp [Y]; positivity
    have hF := roundedModel_error_le hv hK hZ hY hYB hw hs
    change |(meanMap v)^[m] (X start ω) - limitFunction v (W ω * (b ^ n / K))| ≤
      T ω + d + L ω at hF
    rw [roundedFactor_eq hv hK0]
    have hh : |X n ω - limitFunction v (W ω * (b ^ n / K))| ≤
        E ω + |(meanMap v)^[m] (X start ω) - limitFunction v (W ω * (b ^ n / K))| :=
      abs_sub_le _ _ _
    dsimp only [G]
    linarith
  exact (measureReal_abs_le_of_integral hGi hGn habs hε).trans_lt
    ((div_lt_iff₀ hε).2 (by simpa only [mul_comm δ ε] using hG))

-- Rewrite the one-step count fluctuation in the units used by the density process.
private lemma integral_density_error_eq {K v : ℝ} (hK : 0 < K) (z₀ j : ℕ) :
    (∫ ω, |density v K U z₀ (j + 1) ω - meanMap v (density v K U z₀ j ω)| ∂μ) =
      (∫ ω, |(process (replicationProb v K) U z₀ (j + 1) ω : ℝ) -
        process (replicationProb v K) U z₀ j ω *
          (1 + replicationProb v K (process (replicationProb v K) U z₀ j ω))| ∂μ) / K := by
  rw [← integral_div]
  apply integral_congr_ae
  refine ae_of_all μ fun ω => ?_
  have he (z : ℕ) : meanMap v (z / K) = (z : ℝ) * (1 + replicationProb v K z) / K := by
    rw [meanMap, replicationProb_eq_div v hK]
    ring
  simp only [density, moleculeCount, he, ← sub_div, abs_div, abs_of_pos hK]

private lemma sqrt_pow_nonnegative {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    √(b ^ n) = (√b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ b n, Real.sqrt_mul (pow_nonneg hb n), ih, pow_succ]

private lemma sqrt_growth_eq {b K : ℝ} (hb : 0 < b) (hK : 0 < K) (z₀ j : ℕ) :
    √(z₀ * b ^ j / 4) / K =
      (√(z₀ : ℝ) / (2 * b) / K) * b ^ (j + 1) * (√b)⁻¹ ^ j := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ (z₀ : ℝ)),
    sqrt_pow_nonnegative hb.le, h4, pow_succ b j]
  have hmul : b * (√b)⁻¹ = √b := by
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hs.ne').2 (by rw [← sq, Real.sq_sqrt hb.le])
  calc
    _ = √(z₀ : ℝ) / (2 * K) * (√b) ^ j := by ring
    _ = √(z₀ : ℝ) / (2 * K) * (b ^ j * (√b)⁻¹ ^ j) := by rw [← mul_pow, hmul]
    _ = _ := by field_simp

private lemma normalized_density_error_le {v K : ℝ} (hv : 0 ≤ v) (hK : 0 < K) (z₀ j : ℕ)
    (hmean : (∫ ω, (process (replicationProb v K) U z₀ j ω : ℝ) ∂μ) ≤ z₀ * (1 + v) ^ j)
    (hmoment : (∫ ω, |(process (replicationProb v K) U z₀ (j + 1) ω : ℝ) -
      process (replicationProb v K) U z₀ j ω *
        (1 + replicationProb v K (process (replicationProb v K) U z₀ j ω))| ∂μ) ≤
          √((∫ ω, (process (replicationProb v K) U z₀ j ω : ℝ) ∂μ) / 4)) :
    (∫ ω, |density v K U z₀ (j + 1) ω - meanMap v (density v K U z₀ j ω)| ∂μ) ≤
      (√(z₀ : ℝ) / (2 * (1 + v)) / K) * (1 + v) ^ (j + 1) * (√(1 + v))⁻¹ ^ j := by
  rw [integral_density_error_eq hK]
  calc
    _ ≤ √((∫ ω, (process (replicationProb v K) U z₀ j ω : ℝ) ∂μ) / 4) / K :=
      div_le_div_of_nonneg_right hmoment hK.le
    _ ≤ √(z₀ * (1 + v) ^ j / 4) / K :=
      div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmean (by norm_num))) hK.le
    _ = _ := sqrt_growth_eq (by positivity) hK z₀ j

/-- **Threshold cycle for a general Michaelis–Menten constant.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Write `n K = ⌊log_{1+v} K⌋₊`. As `K → ∞`, the difference
`density v K U z₀ (n K) - limitFunction v (linearLimit v U z₀ (1 + v) ^ (n K - log_{1+v} K))`
converges to `0` in probability, the real power being `Real.rpow`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2 (the
rounding correction, stated there as convergence in distribution to `0`),
https://doi.org/10.1007/s00285-017-1154-1. -/
public theorem tendstoInMeasure_density_floor_logb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) :
    TendstoInMeasure μ (fun K : ℝ => fun ω =>
        density v K U z₀ ⌊Real.logb (1 + v) K⌋₊ ω -
          limitFunction v (linearLimit v U z₀ ω *
            (1 + v) ^ ((⌊Real.logb (1 + v) K⌋₊ : ℝ) - Real.logb (1 + v) K))) atTop
      (fun _ => 0) := by
  have hb : 1 < 1 + v := by linarith
  have hs : 1 < √(1 + v) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hb
  have hq : (√(1 + v))⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hs), one_mul]
    exact hs
  have hWi : Integrable (linearLimit v U z₀) μ :=
    (memLp_linearLimit hU hv0 hv1 z₀).integrable (by norm_num)
  refine roundedCycle_from_bounds hU hv0 z₀ (fun p n => integrable_process hU.measurable p z₀ n)
    (process_le_two_pow_mul (fun _ => v) U z₀) hWi (linearLimit_nonneg hU hv0 hv1 z₀)
    (tendsto_integral_abs_sub_linearLimit hU hv0 hv1 z₀)
    (A := √(z₀ : ℝ) / (2 * (1 + v))) (by positivity) (by positivity) hq ?_
  intro K hK j
  have hp (z : ℕ) : replicationProb v K z ∈ Icc (0 : ℝ) 1 :=
    ⟨(replicationProb_mem_Icc hv0.le hK z).1, (replicationProb_mem_Icc hv0.le hK z).2.trans hv1⟩
  exact normalized_density_error_le hv0.le hK z₀ j
    (integral_process_le hU ⟨hv0.le, hv1⟩ (fun z => (replicationProb_mem_Icc hv0.le hK z).2) z₀ j)
    (integral_abs_process_succ_sub_le hU hp z₀ j)

/-! ### The full trajectory about the threshold -/

-- At each fixed offset the one-cycle errors are summable in L¹ over the thresholds.
-- The bound uses the first moment at cycle `j`, not the worst-case population `2 ^ j * z₀`.
private lemma ae_density_step [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) :
    ∀ᵐ ω ∂μ, ∀ k : ℤ, Tendsto (fun m : ℕ =>
      density v ((1 + v) ^ m) U z₀ ((m : ℤ) + (k + 1)).toNat ω -
        meanMap v (density v ((1 + v) ^ m) U z₀ ((m : ℤ) + k).toNat ω)) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro k
  let b := 1 + v
  have hb : 1 < b := by dsimp [b]; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb
  let j (m : ℕ) := ((m : ℤ) + k).toNat
  let X (m : ℕ) := density v (b ^ m) U z₀
  let D (m : ℕ) (ω : Ω) := X m (j m + 1) ω - meanMap v (X m (j m) ω)
  have hi (m n : ℕ) : Integrable (X m n) μ :=
    (integrable_process hU.measurable (replicationProb v (b ^ m)) z₀ n).div_const _
  have hD (m : ℕ) : Integrable (D m) μ :=
    (hi m (j m + 1)).sub (meanMap_iterate_integrable hv.le (hi m (j m))
      (fun ω => by unfold X density; positivity) 1)
  let C := √((z₀ : ℝ) * b ^ k.toNat / 4)
  have hbound (m : ℕ) : (∫ ω, ‖D m ω‖ ∂μ) ≤ C * (√b / b) ^ m := by
    have hK := pow_pos hb0 m
    have hp (z : ℕ) : replicationProb v (b ^ m) z ∈ Icc (0 : ℝ) 1 :=
      ⟨(replicationProb_mem_Icc hv.le hK z).1, (replicationProb_mem_Icc hv.le hK z).2.trans hv1⟩
    have hmean := integral_process_le hU ⟨hv.le, hv1⟩
      (fun z => (replicationProb_mem_Icc hv.le hK z).2) z₀ (j m)
    have hj : j m ≤ k.toNat + m := by dsimp [j]; omega
    simp only [D, X, Real.norm_eq_abs, integral_density_error_eq hK]
    refine (div_le_div_of_nonneg_right (integral_abs_process_succ_sub_le hU hp z₀ (j m))
      hK.le).trans ?_
    rw [div_pow, ← mul_div_assoc, ← sqrt_pow_nonnegative hb0.le]
    unfold C
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div, mul_assoc, ← pow_add]
    apply div_le_div_of_nonneg_right _ hK.le
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (hmean.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hj) (Nat.cast_nonneg _))) (by norm_num)
  have hq : √b / b < 1 := (div_lt_one hb0).2 (Real.sqrt_lt' hb0 |>.2 (by nlinarith))
  have hs := (summable_geometric_of_lt_one (by positivity) hq).mul_left C
  have hsum : ∑' m, eLpNorm (D m) 1 μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' m : ℕ, C * (√b / b) ^ m))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by unfold C; positivity) hs]
    refine tsum_le_tsum fun m => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hD m).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hD m)]
    exact ENNReal.ofReal_le_ofReal (hbound m)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hsum] with ω hω
  refine hω.of_norm.tendsto_atTop_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (-k).toNat] with m hm
  have he : ((m : ℤ) + (k + 1)).toNat = j m + 1 := by dsimp [j]; omega
  rw [he]

-- Along any subsequence on which the central value converges, vanishing errors give the
-- entire orbit. Reflection of convergence by the mean map supplies the negative offsets.
private lemma tendsto_density_orbit {v W : ℝ} (hv : 0 ≤ v) (hW : 0 ≤ W)
    (X : ℕ → ℤ → ℝ) (hX : ∀ n k, 0 ≤ X n k)
    (h0 : Tendsto (fun n => X n 0) atTop (𝓝 (limitFunction v W)))
    (he : ∀ k, Tendsto (fun n => X n (k + 1) - meanMap v (X n k)) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 (fun k : ℤ => limitFunction v ((1 + v) ^ k * W))) := by
  let L (k : ℤ) := limitFunction v ((1 + v) ^ k * W)
  have hb : 0 < 1 + v := by positivity
  let P (k : ℤ) := Tendsto (fun n => X n k) atTop (𝓝 (L k))
  have hstep (k : ℤ) : P (k + 1) ↔ P k := by
    unfold P
    have hL : L (k + 1) = meanMap v (L k) := by
      unfold L
      rw [zpow_add₀ hb.ne', zpow_one, mul_comm _ (1 + v), mul_assoc,
        limitFunction_mul hv (by positivity)]
    have hpos : 0 ≤ L k := limitFunction_nonnegative hv (by positivity)
    rw [hL, ← tendsto_meanMap_iff hv (fun n => hX n k) hpos]
    constructor
    · intro h
      simpa only [sub_sub_cancel, sub_zero] using h.sub (he k)
    · intro h
      simpa only [sub_add_cancel, zero_add] using (he k).add h
  apply tendsto_pi_nhds.mpr
  intro k
  change P k
  induction k using Int.induction_on with
  | zero => simpa [P, L] using h0
  | succ k ih => exact (hstep k).mpr ih
  | pred k ih =>
    rw [← hstep, sub_add_cancel]
    exact ih

end Domains.Biology.Biochemistry.PCRObservabilityThreshold

namespace WantedExt.Biology.Biochemistry.PCRObservabilityThresholdWanted

open MeasureTheory Filter Topology
open MathlibExt.Probability.SizeDependentSplitting
open Domains.Biology.Biochemistry.PCRObservabilityThreshold

/-- **Observability of real-time PCR at cycle log base 1+v of K.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Along the Michaelis–Menten constants `K = (1 + v) ^ m`, for
which `log_{1+v} K = m` is an integer, the density after `m` cycles converges in distribution
to `limitFunction v (linearLimit v U z₀)` as `m → ∞`: for every bounded continuous
`g : ℝ → ℝ`, `∫ g (density v ((1 + v) ^ m) U z₀ m) dμ` converges to
`∫ g (limitFunction v (linearLimit v U z₀)) dμ`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 2,
https://doi.org/10.1007/s00285-017-1154-1. -/
public theorem tendsto_integral_density_logb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, g (density v ((1 + v) ^ m) U z₀ m ω) ∂μ) atTop
      (𝓝 (∫ ω, g (limitFunction v (linearLimit v U z₀ ω)) ∂μ)) := by
  have hb : 1 < 1 + v := lt_add_of_pos_right 1 hv0
  have h := (tendstoInMeasure_density_floor_logb hU hv0 hv1 z₀).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hlim : TendstoInMeasure μ (fun m : ℕ => density v ((1 + v) ^ m) U z₀ m) atTop
      (fun ω => limitFunction v (linearLimit v U z₀ ω)) := by
    simpa only [tendstoInMeasure_iff_norm, Function.comp_apply, Real.logb_pow,
      Real.logb_self_eq_one hb, mul_one, Nat.floor_natCast, sub_self, Real.rpow_zero,
      sub_zero] using h
  have hmeas (m : ℕ) : AEMeasurable (density v ((1 + v) ^ m) U z₀ m) μ :=
    ((integrable_process (μ := μ) hU.measurable (replicationProb v ((1 + v) ^ m)) z₀ m).div_const
      ((1 + v) ^ m)).aemeasurable
  have hd := hlim.tendstoInDistribution hmeas
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hd.forall_aemeasurable hd.aemeasurable_limit).mp hd g

/-- **Convergence of the density sequences around the threshold cycle.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`, and
fix the initial count `z₀`. Along `K = (1 + v) ^ m`, the random sequences
`k ↦ density v K U z₀ (m + k)`, `k ∈ ℤ` (with cycle index `(m + k).toNat`, so `0` for
`m + k < 0`), converge in distribution in `ℤ → ℝ` with the product topology to
`k ↦ limitFunction v ((1 + v) ^ k linearLimit v U z₀)`: for every bounded continuous
`G : (ℤ → ℝ) → ℝ` the expectations of `G` converge. Where `linearLimit v U z₀ ≥ 0`,
`limitFunction_pow_mul` identifies the entry `k ≥ 0` of the limit with
`(meanMap v)^[k] (limitFunction v (linearLimit v U z₀))`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Corollary 1 and
Eq. (6), https://doi.org/10.1007/s00285-017-1154-1. -/
public theorem tendsto_integral_density_sequence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (G : BoundedContinuousFunction (ℤ → ℝ) ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, G (fun k : ℤ =>
        density v ((1 + v) ^ m) U z₀ ((m : ℤ) + k).toNat ω) ∂μ) atTop
      (𝓝 (∫ ω, G (fun k : ℤ => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω)) ∂μ)) := by
  have hb : 1 < 1 + v := by linarith
  have hcenter : TendstoInMeasure μ (fun m : ℕ => density v ((1 + v) ^ m) U z₀ m)
      atTop (fun ω => limitFunction v (linearLimit v U z₀ ω)) := by
    have h := tendstoInMeasure_density_floor_logb hU hv0 hv1 z₀
    rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    simpa only [Function.comp_def, Real.logb_pow, Real.logb_self_eq_one hb, mul_one,
      Nat.floor_natCast, sub_self, Real.rpow_zero, Real.dist_eq, sub_zero] using
      (h ε hε).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae fun ε hε =>
    (hcenter ε hε).comp hns
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖G‖) ?_
    (integrable_const _) (fun _ => ae_of_all _ fun _ => G.norm_coe_le_norm _) ?_⟩
  · intro i
    apply Measurable.aestronglyMeasurable
    apply G.continuous.measurable.comp
    apply Measurable.of_eval
    intro k
    exact ((measurable_from_nat (f := fun z : ℕ => (z : ℝ))).comp
      (measurable_process hU.measurable _ _ _)).div_const _
  · filter_upwards [hae, linearLimit_nonneg hU hv0 hv1 z₀, ae_density_step hU hv0 hv1 z₀]
      with ω hω hW he
    apply G.continuous.continuousAt.tendsto.comp
    refine tendsto_density_orbit hv0.le hW _ (fun n k => by unfold density; positivity) ?_
      (fun k => (he k).comp (hns.comp hms.tendsto_atTop))
    simpa only [add_zero, Int.toNat_natCast] using hω

end WantedExt.Biology.Biochemistry.PCRObservabilityThresholdWanted
