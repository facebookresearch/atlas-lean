/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Asymptotics.WeightedPrimitive
public import MathlibExt.Probability.ContinuousDoob
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Continuous-time limits of right-continuous martingales

Let `M` be a real-valued martingale on a probability space, square-integrable at every `t ≥ 0`,
with almost surely right-continuous paths. If its second moments are uniformly bounded, `M(t)`
converges almost surely to an integrable limit, and the integer-time means converge to its mean.

If `E[M(t)²] ≤ B exp(k t)` for all `t ≥ 0`, with `B ≥ 0`, then `M(t) / (t^r exp(a t)) → 0`
almost surely whenever `r ≥ 0`, `a > 0`, and `2 a > k`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory.RightContinuousMartingale

open MathlibExt.Analysis.WeightedPrimitive

section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ :
    Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
/-- Right continuity at all nonnegative times on a single event of full measure. -/
abbrev RightContinuousPaths (M : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) := ∀ᵐ w ∂μ, ∀ t,
    ContinuousWithinAt (fun u => M u w) (Ici t) t
/-- Second moment at the specified time. -/
abbrev energy (M : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (t : ℝ≥0) := ∫ w, M t w ^ 2 ∂μ
private abbrev peak (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) := ⨆ s : Icc (0 : ℝ≥0) t,
    ENNReal.ofReal |M s w|

private lemma mart_peak (hm : Martingale M ℱ μ) (hr : RightContinuousPaths M μ) (h2 :
    ∀ t, MemLp (M t) 2 μ) (t : ℝ≥0) :
    AEMeasurable (peak M t) μ ∧ (∫⁻ w, peak M t w ^ 2 ∂μ) ≤ ENNReal.ofReal (4 * energy M μ t) := by
  obtain ⟨hmeas, hbound⟩ := hm.aemeasurable_iSup_and_lintegral_sq_le_of_rightContinuous hr h2 t
  rw [← ofReal_integral_eq_lintegral_ofReal (h2 t).integrable_sq (.of_forall fun w => sq_nonneg _),
    ←ENNReal.ofReal_ofNat 4,
    ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] at hbound
  exact ⟨hmeas, hbound⟩

private lemma increment_energy (hm : Martingale M ℱ μ) (h2 : ∀ t, MemLp (M t) 2 μ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (∫ w, (M t w - M s w) ^ 2 ∂μ) = energy M μ t - energy M μ s := by
  have hi := (h2 t).integrable_mul (h2 s)
  have hcond := (condExp_mul_of_stronglyMeasurable_right (hm.stronglyMeasurable s) hi
    (hm.integrable t)).trans
    ((hm.condExp_ae_eq hst).mul (.refl (ae μ) (M s)))
  have hcross : (∫ w, M t w * M s w ∂μ) = energy M μ s := by
    refine (integral_condExp (ℱ.le s) (f := M t * M s)).symm.trans (integral_congr_ae ?_)
    filter_upwards [hcond] with w hw; simpa only [sq, Pi.mul_apply] using hw
  have hf (w : Ω) : (M t w - M s w) ^ 2 = (M t w) ^ 2 + (M s w) ^ 2 - 2 * (M t w * M s w) := by ring
  simp_rw [hf]
  rw [integral_sub (f := fun w => M t w ^ 2 + M s w ^ 2) (g := fun w => 2 *
    (M t w * M s w)) ((h2 t).integrable_sq.add (h2 s).integrable_sq) (hi.const_mul 2),
    integral_add (h2 t).integrable_sq (h2 s).integrable_sq, integral_const_mul,
      hcross]; unfold energy; ring

private def shifted (M : ℝ≥0 → Ω → ℝ) (s u : ℝ≥0) (w : Ω) := M (s + u) w - M s w
private lemma shifted_mart (hm : Martingale M ℱ μ) (s : ℝ≥0) :
    ∃ 𝒢 : Filtration ℝ≥0 mΩ, Martingale (shifted M s) 𝒢 μ := by
  let 𝒢 : Filtration ℝ≥0 mΩ := ⟨fun u => ℱ (s + u), fun _ _ h => ℱ.mono (add_le_add_right h s),
    fun u => ℱ.le _⟩
  have h1 : Martingale (fun u => M (s + u)) 𝒢 μ :=
    ⟨fun u => hm.1 _, fun i j hij => hm.2 _ _ (add_le_add_right hij _)⟩
  have hs : StronglyMeasurable[𝒢 ⊥] (M s) := by
    change StronglyMeasurable[ℱ (s + 0)] _
    rw [add_zero]
    exact hm.1 s
  exact ⟨𝒢, h1.sub (martingale_const_fun 𝒢 μ hs (hm.integrable s))⟩

private lemma block_peak (hm : Martingale M ℱ μ) (hr : RightContinuousPaths M μ) (h2 :
    ∀ t, MemLp (M t) 2 μ) (s : ℝ≥0) :
    AEMeasurable (peak (shifted M s) 1) μ ∧ (∫⁻ w, peak (shifted M s) 1 w ^ 2 ∂μ) ≤
      ENNReal.ofReal (4 * (energy M μ (s + 1) - energy M μ s)) := by
  obtain ⟨𝒢, hm'⟩ := shifted_mart hm s
  have hr' : RightContinuousPaths (shifted M s) μ := by
    filter_upwards [hr] with w hw u
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact (hw (s + u)).comp (continuous_const_add s).continuousWithinAt
      (fun y h => add_le_add_right h s)
  have h := mart_peak hm' hr' (fun u => (h2 (s + u)).sub (h2 s)) 1
  rwa [show energy (shifted M s) μ 1 = _ from increment_energy hm h2 (le_self_add : s ≤ s + 1)] at h

omit [IsProbabilityMeasure μ] in
private lemma ae_small_of_summable {U : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, AEMeasurable (U n) μ) {a : ℕ → ℝ}
    (ha : Summable a) (h₀ : ∀ n, 0 ≤ a n) (hb : ∀ n, (∫⁻ w, U n w ^ 2 ∂μ) ≤ ENNReal.ofReal (a n)) :
    ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 0) := by
  have hsum : (∫⁻ w, ∑' n, U n w ^ 2 ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun n => (hm n).pow_const 2)]
    refine (tsum_le_tsum hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg h₀ ha]; exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (.tsum (fun n => (hm n).pow_const 2)) hsum.ne] with w hw
  have h := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne
  have h' := h.ennrpow_const (2 : ℝ)⁻¹
  norm_num [← ENNReal.rpow_natCast_mul] at h'
  exact h'

end

section
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ :
    Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma block_small (hm : Martingale M ℱ μ) (hr : RightContinuousPaths M μ) (h2 :
    ∀ t, MemLp (M t) 2 μ) {B : ℝ}
    (hb : ∀ t, energy M μ t ≤ B) : ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => M t w - M (⌊t⌋₊ : ℝ≥0) w) atTop
      (𝓝 0) := by
  let q (n : ℕ) := energy M μ (n : ℝ≥0)
  let e (n : ℕ) := q (n + 1) - q n
  let U (n : ℕ) := peak (shifted M (n : ℝ≥0)) 1
  have hn (n : ℕ) : 0 ≤ e n := by
    have h := increment_energy hm h2 (show (n : ℝ≥0) ≤
      (n + 1 : ℕ) from by exact_mod_cast Nat.le_succ n)
    change 0 ≤ energy M μ ((n + 1 : ℕ) : ℝ≥0) - energy M μ n
    rw [←h]; exact integral_nonneg fun w => sq_nonneg _
  have hsum : Summable e := summable_of_sum_range_le hn (c := B - q 0) (fun n => by
    rw [show ∑ j ∈ Finset.range n, e j = q n - q 0 from Finset.sum_range_sub q n]; linarith
      [hb (n : ℝ≥0)])
  have hmax (n : ℕ) := block_peak hm hr h2 (n : ℝ≥0)
  have hu := ae_small_of_summable (U := U) (fun n => (hmax n).1) (hsum.mul_left 4)
    (fun n => mul_nonneg (by norm_num) (hn n))
    (fun n => by simpa only [e, q, Nat.cast_add, Nat.cast_one] using (hmax n).2)
  filter_upwards [hu] with w hw
  have h := hw.comp (tendsto_nat_floor_atTop (α := ℝ≥0))
  have hle (t : ℝ≥0) : ENNReal.ofReal |M t w - M (⌊t⌋₊ : ℝ≥0) w| ≤ U ⌊t⌋₊ w := by
    let s : ℝ≥0 := ⌊t⌋₊
    have hst : s ≤ t := Nat.floor_le (zero_le : 0 ≤ t)
    have hle : t - s ≤ 1 := (tsub_le_iff_right.mpr (by simpa only [add_comm] using
      (Nat.lt_floor_add_one t).le))
    have hu := le_iSup (fun u : Icc (0 : ℝ≥0) 1 => ENNReal.ofReal |shifted M s u w|) ⟨t - s,
      zero_le, hle⟩
    change ENNReal.ofReal |M t w - M s w| ≤ peak (shifted M s) 1 w
    simpa only [peak, shifted, add_tsub_cancel_of_le hst] using hu
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hle
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hz

/-- A right-continuous martingale with uniformly bounded second moments converges almost surely
in real time to an integrable limit; its integer-time expectations converge to the
expectation of that limit. -/
lemma exists_ae_tendsto_of_bounded_energy (hm : Martingale M ℱ μ) (hr : RightContinuousPaths M μ)
    (h2 : ∀ t, MemLp (M t) 2 μ)
    {B : ℝ} (hb : ∀ t, energy M μ t ≤ B) : ∃ V : Ω → ℝ, Integrable V μ ∧
      (∀ᵐ w ∂μ, Tendsto (fun t => M t w) atTop (𝓝 (V w))) ∧
      Tendsto (fun n : ℕ => ∫ w, M (n : ℝ≥0) w ∂μ) atTop (𝓝 (∫ w, V w ∂μ)) := by
  let 𝒢 : Filtration ℕ mΩ := ⟨fun n => ℱ (n : ℝ≥0), fun i j h => ℱ.mono (by exact_mod_cast h),
    fun n => ℱ.le _⟩
  let I (n : ℕ) := M (n : ℝ≥0)
  have hi : Martingale I 𝒢 μ := ⟨fun n => hm.1 _, fun i j h => hm.2 _ _ (by exact_mod_cast h)⟩
  let V := 𝒢.limitProcess I μ
  let U (w : Ω) := ⨆ n : ℕ, peak M n w ^ 2
  have hmax (n : ℕ) := mart_peak hm hr h2 (n : ℝ≥0)
  have hmono (w : Ω) : Monotone (fun n : ℕ => peak M n w ^ 2) := by
    intro i j hij; apply pow_le_pow_left₀ zero_le _
    exact iSup_le fun s => le_iSup (fun t : Icc (0 : ℝ≥0) j => ENNReal.ofReal |M t w|) ⟨s.val,
      s.property.1, s.property.2.trans (by exact_mod_cast hij)⟩
  have hU : AEMeasurable U μ := AEMeasurable.iSup fun n => (hmax n).1.pow_const 2
  have hint : (∫⁻ w, U w ∂μ) ≤ ENNReal.ofReal (4 * B) := by
    rw [show (∫⁻ w, U w ∂μ) = _ from lintegral_iSup' (fun n => (hmax n).1.pow_const 2)
      (.of_forall hmono)]
    exact iSup_le fun n => (hmax n).2.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hb _))
  have hf := ae_lt_top' hU (hint.trans_lt ENNReal.ofReal_lt_top).ne
  let D (w : Ω) := 1 + (U w).toReal
  have hD : Integrable D μ := (integrable_const 1).add
    ((integrable_toReal_iff hU (hf.mono fun _ h => h.ne)).mpr
    (hint.trans_lt ENNReal.ofReal_lt_top).ne)
  have hdom (n : ℕ) : ∀ᵐ w ∂μ, ‖I n w‖ ≤ D w := by
    filter_upwards [hf] with w hw
    have hs := le_iSup (fun s : Icc (0 : ℝ≥0) n => ENNReal.ofReal |M s w|) ⟨n, zero_le, le_rfl⟩
    have hs' := (pow_le_pow_left₀ zero_le hs 2).trans (le_iSup (fun n : ℕ => peak M n w ^ 2) n)
    have h := (ENNReal.toReal_le_toReal (by finiteness) hw.ne).mpr hs'
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg _)] at h
    change |M (n : ℝ≥0) w| ≤ 1 + (U w).toReal
    nlinarith [sq_nonneg (|M (n : ℝ≥0) w|-1), ENNReal.toReal_nonneg (a := U w)]
  have hb1 : ⨆ n, eLpNorm (I n) 1 μ < ⊤ := by
    have hbd (n : ℕ) : eLpNorm (I n) 1 μ ≤ ∫⁻ w, ENNReal.ofReal (D w) ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hi.integrable n).aestronglyMeasurable]
      exact lintegral_mono_ae ((hdom n).mono fun w h => by
        simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal h)
    refine (iSup_le hbd).trans_lt ?_
    rw [←ofReal_integral_eq_lintegral_ofReal hD (.of_forall fun w => add_nonneg zero_le_one
      ENNReal.toReal_nonneg)]; exact ENNReal.ofReal_lt_top
  have hconv := hi.submartingale.ae_tendsto_limitProcess hb1
  have hVm : AEStronglyMeasurable V μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi.integrable n).aestronglyMeasurable) hconv
  have hV : Integrable V μ := hD.mono' hVm (by
    filter_upwards [ae_all_iff.mpr hdom, hconv] with w hw hl
    exact le_of_tendsto' hl.norm (fun n => hw n))
  refine ⟨V, hV, ?_, tendsto_integral_of_dominated_convergence D
    (fun n => (hi.integrable n).aestronglyMeasurable) hD hdom hconv⟩
  filter_upwards [hconv, block_small hm hr h2 hb] with w hwn hwr
  have hlim := hwr.add (hwn.comp (tendsto_nat_floor_atTop (α := ℝ≥0)))
  simpa only [I, Function.comp_def, Pi.add_apply, sub_add_cancel, zero_add, V] using hlim

end

section
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ :
    Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
/-- A martingale with almost surely right-continuous paths and an exponential second-moment bound
vanishes after division by a faster weight, provided the weight's squared exponential rate
exceeds the bound's rate. -/
lemma ae_tendsto_div_weight (hm : Martingale M ℱ μ) (hr : RightContinuousPaths M μ) (h2 :
    ∀ t, MemLp (M t) 2 μ)
    {B a k r : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hk : k < 2 * a) (hR : 0 ≤ r)
    (he : ∀ t : ℝ≥0, energy M μ t ≤ B * exp (k * t)) :
    ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => M t w / weight r a t) atTop (𝓝 0) := by
  let C := 4 * B * exp k
  let q := exp (k - 2 * a)
  have hq : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hC : 0 ≤ C := by unfold C; positivity
  let U (n : ℕ) (w : Ω) := ENNReal.ofReal (exp (-a * n)) * peak M (n + 1) w
  have hpeak (n : ℕ) := mart_peak hm hr h2 ((n : ℝ≥0) + 1)
  have hU (n : ℕ) : AEMeasurable (U n) μ := aemeasurable_const.mul (hpeak n).1
  have hbound (n : ℕ) : (∫⁻ w, U n w ^ 2 ∂μ) ≤ ENNReal.ofReal (C * q ^ n) := by
    have hi := he ((n : ℝ≥0) + 1)
    have hc : ENNReal.ofReal (exp (-a * n)) ^ 2 * ENNReal.ofReal (4 * energy M μ ((n : ℝ≥0) + 1)) ≤
      ENNReal.ofReal (C * q ^ n) := by
      rw [←ENNReal.ofReal_pow (exp_pos _).le, ←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ exp (-a * n) ^ 2 * (4 * (B * exp (k * (((n : ℝ≥0) + 1) : ℝ≥0)) )) := by gcongr
        _ = C * q ^ n := by
          push_cast; unfold C q; rw [← exp_nat_mul, ← exp_nat_mul]
          rw [show ∀ A B C : ℝ, A * (4 * (B * C)) = 4 * B * (A * C) by intros; ring]
          simp only [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    unfold U; simp only [mul_pow]
    rw [lintegral_const_mul'' (f := fun w => peak M ((n : ℝ≥0) + 1) w ^ 2) _
      ((hpeak n).1.pow_const 2)]
    exact (mul_le_mul_right (hpeak n).2 _).trans hc
  have h := ae_small_of_summable hU ((summable_geometric_of_lt_one (exp_pos _).le hq).mul_left C)
    (fun n => mul_nonneg hC (pow_nonneg (exp_pos _).le _)) hbound
  filter_upwards [h] with w hw
  have hu := hw.comp (tendsto_nat_floor_atTop (α := ℝ≥0))
  have hle : ∀ᶠ t : ℝ≥0 in atTop, ENNReal.ofReal |M t w / weight r a t| ≤ U ⌊t⌋₊ w := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    let n := ⌊t⌋₊
    have hn : (n : ℝ≥0) ≤ t := Nat.floor_le zero_le
    have hE : exp (a * (n : ℝ)) ≤ exp (a * t) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ t by exact_mod_cast hn) ha.le)
    have hwgt : 0 < weight r a t := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le (show (1 : ℝ) ≤
      t from ht)) _) (exp_pos _)
    have hnorm : |M t w / weight r a t| ≤ exp (-a * n)*|M t w| := by
      rw [abs_div, abs_of_pos hwgt, neg_mul, exp_neg, inv_mul_eq_div]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (exp_pos _)
        (hE.trans (le_mul_of_one_le_left (exp_pos _).le
        (one_le_rpow (show (1 : ℝ) ≤ t from ht) hR)))
    have hs := le_iSup (fun u : Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1) => ENNReal.ofReal |M u w|) ⟨t,
      zero_le, (Nat.lt_floor_add_one t).le⟩
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_mul (exp_pos _).le]; exact mul_le_mul_right hs _
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => zero_le) hle
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim

end

end MeasureTheory.RightContinuousMartingale

end
