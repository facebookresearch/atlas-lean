/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.LatticeConstants

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Sharpe–Lotka–Feller renewal theorem

Under the hypotheses of `tendsto_exp_neg_mul_births`, including direct Riemann integrability
of the tilted forcing, the exponentially scaled birth rate tends to the integral of that
forcing divided by the mean of the tilted maternity density.

## References

* Feller, *On the integral equation of renewal theory* (1941).
* Franco, Gyllenberg and Diekmann, *One dimensional reduction of a renewal equation for a
  measure-valued function of time describing population dynamics* (2021), Theorem 5.4.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.SharpeLotkaFellerRenewalWanted

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

/-- **Direct Riemann integrability** (Franco, Gyllenberg and Diekmann 2021, Definition 5.3). A
function `f`, nonnegative on `[0, ∞)`, is directly Riemann integrable when, for the partition
`0 < h < 2h < ⋯` of `[0, ∞)`, the upper and lower Riemann sums
`∑_n h · sup_{[nh, (n+1)h]} f` and `∑_n h · inf_{[nh, (n+1)h]} f` are finite for every `h > 0`
and tend to the same finite limit as `h → 0`. The sums are taken in `[0, ∞]`, so the upper sum
is finite only when `f` is bounded on every cell and the series converges.

Source: Franco, Gyllenberg and Diekmann (2021), Definition 5.3. -/
def DirectlyRiemannIntegrable (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ f t) ∧
    (∀ h : ℝ, 0 < h →
      ∑' n : ℕ, ENNReal.ofReal h * ⨆ t ∈ Icc (n * h) ((n + 1) * h), ENNReal.ofReal (f t) ≠ ⊤) ∧
    ∃ I : ENNReal, I ≠ ⊤ ∧
      Tendsto (fun h : ℝ => ∑' n : ℕ,
        ENNReal.ofReal h * ⨆ t ∈ Icc (n * h) ((n + 1) * h), ENNReal.ofReal (f t))
        (𝓝[>] 0) (𝓝 I) ∧
      Tendsto (fun h : ℝ => ∑' n : ℕ,
        ENNReal.ofReal h * ⨅ t ∈ Icc (n * h) ((n + 1) * h), ENNReal.ofReal (f t))
        (𝓝[>] 0) (𝓝 I)

private def cell (h : ℝ) (n : ℕ) : Set ℝ := Icc (n * h) ((n + 1) * h)

private lemma mem_cell_floor {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    t ∈ cell h ⌊t / h⌋₊ :=
  ⟨(le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht hh.le)),
    ((div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)).le⟩

/-- One upper sum controls the integral, the tail, and the forcing on each cell. -/
private lemma forcing_bounds {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hgn : ∀ t < 0, g t = 0)
    (hdri : DirectlyRiemannIntegrable g) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Summable c ∧
      (∀ n t, t ∈ cell h n → g t ≤ c n) ∧ Integrable g ∧ Tendsto g atTop (𝓝 0) := by
  let u : ℕ → ℝ≥0∞ := fun n => ⨆ t ∈ cell h n, ENNReal.ofReal (g t)
  have hs : (∑' n, u n) ≠ ∞ := by
    have he := hdri.2.1 h hh
    change (∑' n, ENNReal.ofReal h * u n) ≠ ∞ at he
    rw [ENNReal.tsum_mul_left] at he
    intro ht
    exact he (by simp [ht, ENNReal.ofReal_ne_zero_iff.mpr hh])
  have hu (n : ℕ) : u n ≠ ∞ := ne_top_of_le_ne_top hs (le_tsum u n)
  let c : ℕ → ℝ := fun n => (u n).toReal
  have hc0 (n : ℕ) : 0 ≤ c n := ENNReal.toReal_nonneg
  have hc : Summable c := ENNReal.summable_toReal hs
  have hle (n : ℕ) (t : ℝ) (ht : t ∈ cell h n) : ENNReal.ofReal (g t) ≤ u n :=
    le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hgc (n : ℕ) (t : ℝ) (ht : t ∈ cell h n) : g t ≤ c n := by
    simpa only [ENNReal.toReal_ofReal (hg0 t)] using ENNReal.toReal_mono (hu n) (hle n t ht)
  refine ⟨c, hc0, hc, hgc, ⟨hg.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    calc
      (∫⁻ t, ENNReal.ofReal (g t)) ≤ ∫⁻ t, ∑' n, (cell h n).indicator (fun _ => u n) t := by
        apply lintegral_mono
        intro t
        by_cases ht : 0 ≤ t
        · have hm := mem_cell_floor hh ht
          exact (hle _ t hm).trans
            (by simpa only [indicator_of_mem hm] using
              (le_tsum (fun n => (cell h n).indicator (fun _ => u n) t)
                ⌊t / h⌋₊))
        · simp [hgn t (lt_of_not_ge ht)]
      _ = ENNReal.ofReal h * ∑' n, u n := by
        rw [lintegral_tsum (fun n => (measurable_const.indicator
          (show MeasurableSet (cell h n) from measurableSet_Icc)).aemeasurable),
          ← ENNReal.tsum_mul_left]
        congr 1
        funext n
        rw [lintegral_indicator_const (show MeasurableSet (cell h n) from measurableSet_Icc),
          mul_comm]
        change volume (Icc ((n : ℝ) * h) (((n : ℝ) + 1) * h)) * u n =
          ENNReal.ofReal h * u n
        rw [Real.volume_Icc, show ((n : ℝ) + 1) * h - (n : ℝ) * h = h by ring]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.lt_top
  · have hf : Tendsto (fun t : ℝ => ⌊t / h⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_div_const_atTop_of_pos hh).mpr tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hc.tendsto_atTop_zero.comp hf) (Eventually.of_forall hg0)
      ((eventually_ge_atTop 0).mono fun t ht => hgc _ _ (mem_cell_floor hh ht))

private lemma integrable_past {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ T, ∃ M, ∀ t ≤ T, |f t| ≤ M)
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (t : ℝ) :
    Integrable (fun a => f (t - a)) μ := by
  obtain ⟨M, hM⟩ := hb t
  exact (integrable_const M).mono'
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (hμ.mono fun a ha => by
    simpa only [Real.norm_eq_abs] using hM (t - a) (sub_le_self t ha))

/-- A positive discount makes convolution by the interarrival law a strict contraction
on every bounded past. -/
private lemma renewal_comparison {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 < a) {d : ℝ → ℝ} (hd : Measurable d)
    (hdn : ∀ t < 0, d t = 0) {T K : ℝ} (hdb : ∀ t ≤ T, |d t| ≤ K)
    (hsub : ∀ t ≤ T, d t ≤ ∫ a, d (t - a) ∂μ) :
    ∀ t ≤ T, d t ≤ 0 := by
  let w : ℝ → ℝ := fun t => exp (-t) * d t
  let M := sSup (w '' Iic T)
  have hw0 : 0 ∈ w '' Iic T := by
    refine ⟨min T (-1), min_le_left _ _, ?_⟩
    simp [w, hdn _ (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (-1 : ℝ) < 0))]
  have hK : 0 ≤ K := (abs_nonneg _).trans (hdb T le_rfl)
  have hb : BddAbove (w '' Iic T) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases hn : t < 0
    · simpa [w, hdn t hn] using hK
    · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hdb t ht))
        (exp_pos _).le).trans (mul_le_of_le_one_left hK (exp_le_one_iff.mpr (by linarith)))
  have hM0 : 0 ≤ M := le_csSup hb hw0
  have hM (t : ℝ) (ht : t ≤ T) : w t ≤ M := le_csSup hb ⟨t, ht, rfl⟩
  have he : Integrable (fun a : ℝ => exp (-a)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (hμ.mono fun a ha => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (by linarith)
  have hstrict : (∫ a, exp (-a) ∂μ) < 1 := by
    have hpos : ∀ᵐ a : ℝ ∂μ, 0 < 1 - exp (-a) :=
      hμ.mono fun a ha => sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    have hn : ∀ᵐ a : ℝ ∂μ, 0 ≤ 1 - exp (-a) := hpos.mono fun _ ha => ha.le
    have hei := (integrable_const (1 : ℝ)).sub he
    by_contra! hle
    have hz : (∫ a, 1 - exp (-a) ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg_of_ae hn)
      rw [integral_sub (integrable_const _) he]
      simpa using hle
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn hei).1 hz
    exact (hpos.and hae).exists.elim fun a ha => ha.1.ne' ha.2
  have hle : M ≤ M * ∫ a, exp (-a) ∂μ := by
    apply csSup_le ⟨0, hw0⟩
    rintro _ ⟨t, ht, rfl⟩
    have hdint : Integrable (fun a => d (t - a)) μ :=
      (integrable_const K).mono'
        (hd.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (hμ.mono fun a ha => by
        simpa only [Real.norm_eq_abs] using hdb _ ((sub_le_self _ ha.le).trans ht))
    calc
      w t ≤ exp (-t) * ∫ a, d (t - a) ∂μ :=
        mul_le_mul_of_nonneg_left (hsub t ht) (exp_pos _).le
      _ = ∫ a, exp (-t) * d (t - a) ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ a, M * exp (-a) ∂μ := by
        apply integral_mono_ae (hdint.const_mul _) (he.const_mul _)
        filter_upwards [hμ] with a ha
        have hx := mul_le_mul_of_nonneg_right
          (hM (t - a) ((sub_le_self _ ha.le).trans ht)) (exp_pos (-a)).le
        have heq : -(t - a) + -a = -t := by ring
        rwa [show w (t - a) * exp (-a) = exp (-t) * d (t - a) by
          change exp (-(t - a)) * d (t - a) * exp (-a) = _
          rw [mul_right_comm, ← exp_add, heq]] at hx
      _ = M * ∫ a, exp (-a) ∂μ := integral_const_mul _ _
  have hMz : M = 0 := by
    by_contra h
    exact (not_le_of_gt (mul_lt_of_lt_one_right (lt_of_le_of_ne hM0 (Ne.symm h)) hstrict)) hle
  intro t ht
  exact nonpos_of_mul_nonpos_right (by simpa only [hMz] using hM t ht) (exp_pos _)

private lemma exists_positive_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 < a) : ∃ h : ℝ, 0 < h ∧ 0 < μ.real (Ioi h) := by
  have hcover : (⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1))) = Ioi 0 := by
    ext a
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨n, hn⟩ => (by positivity : 0 < 1 / ((n : ℝ) + 1)).trans hn,
      fun ha => exists_nat_one_div_lt ha⟩
  have hn : μ (Ioi 0) ≠ 0 := by
    intro hz
    have hno : ∀ᵐ a ∂μ, a ∉ Ioi 0 := by
      rw [ae_iff, show {a | ¬ a ∉ Ioi (0 : ℝ)} = Ioi 0 by ext a; simp]
      exact hz
    exact (hμ.and hno).exists.elim fun _ ha => ha.2 ha.1
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (by rwa [hcover])
  exact ⟨1 / ((n : ℝ) + 1), by positivity,
    ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)⟩

private noncomputable def step (b t : ℝ) : ℝ := (Ici b).indicator (fun _ => 1) t

private lemma step_measurable (b : ℝ) : Measurable (step b) :=
  measurable_const.indicator measurableSet_Ici

private lemma step_bounds (b t : ℝ) : 0 ≤ step b t ∧ step b t ≤ 1 := by
  by_cases ht : t ∈ Ici b <;> simp [step, ht]

private lemma step_balance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 < a) (b t : ℝ) :
    step b t - (∫ a, step b (t - a) ∂μ) =
      if b ≤ t then μ.real (Ioi (t - b)) else 0 := by
  have he : (fun a => step b (t - a)) = (Iic (t - b)).indicator (fun _ => 1) := by
    funext a
    have hh : t - a ∈ Ici b ↔ a ∈ Iic (t - b) := by
      simp only [mem_Ici, mem_Iic]
      constructor <;> intro h <;> linarith
    by_cases ha : a ∈ Iic (t - b) <;> simp [step, hh, ha]
  rw [he, integral_indicator_const (1 : ℝ) measurableSet_Iic]
  by_cases ht : b ≤ t
  · have hc := measureReal_compl (μ := μ) (s := Iic (t - b)) measurableSet_Iic
    have hu : μ.real univ = 1 := by simp [Measure.real]
    rw [compl_Iic, hu] at hc
    simpa [step, ht] using hc.symm
  · have hne : ∀ᵐ a ∂μ, a ∉ Iic (t - b) :=
      hμ.mono fun a ha hb => ht (by have := mem_Iic.mp hb; linarith)
    rw [ae_iff, show {a | ¬ a ∉ Iic (t - b)} = Iic (t - b) by ext a; simp] at hne
    simp [step, ht, Measure.real, hne]

/-- Compare the solution with a finite sum of translated step functions on each past. -/
private lemma renewal_bounded {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 < a) {y g : ℝ → ℝ} (hy : Measurable y)
    (hyn : ∀ t < 0, y t = 0) (hyb : ∀ T, ∃ M, ∀ t ≤ T, |y t| ≤ M)
    (hg0 : ∀ t, 0 ≤ g t) (hgn : ∀ t < 0, g t = 0)
    (hren : ∀ t, y t = g t + ∫ a, y (t - a) ∂μ)
    {h : ℝ} (hh : 0 < h) (hqh : 0 < μ.real (Ioi h)) {c : ℕ → ℝ}
    (hc0 : ∀ n, 0 ≤ c n) (hc : Summable c)
    (hgc : ∀ n t, t ∈ cell h n → g t ≤ c n) :
    ∃ M, ∀ t, 0 ≤ y t ∧ y t ≤ M := by
  have hμ0 : ∀ᵐ a ∂μ, 0 ≤ a := hμ.mono fun _ ha => ha.le
  have hy0 (t : ℝ) : 0 ≤ y t := by
    obtain ⟨K, hK⟩ := hyb t
    have h := renewal_comparison hμ hy.neg (d := fun s => -y s)
      (fun s hs => by simp [hyn s hs]) (T := t)
      (fun s hs => by simpa only [abs_neg] using hK s hs) ?_ t le_rfl
    · exact neg_nonpos.mp h
    · intro s _
      rw [integral_neg]
      linarith [hren s, hg0 s]
  let q := μ.real (Ioi h)
  let w : ℕ → ℝ := fun n => c n / q
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (hc0 n) hqh.le
  have hws : Summable w := hc.div_const _
  refine ⟨∑' n, w n, fun T => ⟨hy0 T, ?_⟩⟩
  let N := ⌊T / h⌋₊ + 1
  let s : ℝ → ℝ := fun t => ∑ n ∈ Finset.range N, w n * step (n * h) t
  have hsm : Measurable s := Finset.measurable_sum _ fun n _ =>
    measurable_const.mul (step_measurable _)
  have hsn (t : ℝ) (ht : t < 0) : s t = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    have hn : t ∉ Ici ((n : ℝ) * h) := not_le_of_gt (ht.trans_le (by positivity))
    simp [step, hn]
  have hsb (t : ℝ) : 0 ≤ s t ∧ s t ≤ ∑' n, w n := by
    refine ⟨Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (step_bounds _ _).1, ?_⟩
    exact (Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (hw n)
      (step_bounds _ _).2).trans (hws.sum_le_tsum _ fun n _ => hw n)
  have hsi (t : ℝ) : Integrable (fun a => s (t - a)) μ :=
    (integrable_const (∑' n, w n)).mono'
      (hsm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (hsb (t - a)).1]
      exact (hsb (t - a)).2)
  have hsuper (t : ℝ) (ht : t ≤ T) : g t ≤ s t - ∫ a, s (t - a) ∂μ := by
    have hfi (n : ℕ) : Integrable (fun a => w n * step (n * h) (t - a)) μ := by
      have hm : Measurable (fun a => step (n * h) (t - a)) :=
        (step_measurable (n * h)).comp (measurable_const.sub measurable_id)
      apply (integrable_const (w n)).mono' (hm.const_mul (w n)).aestronglyMeasurable
      exact ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw n) (step_bounds _ _).1)]
        exact mul_le_of_le_one_right (hw n) (step_bounds _ _).2
    change g t ≤ (∑ n ∈ Finset.range N, w n * step (n * h) t) -
      ∫ a, ∑ n ∈ Finset.range N, w n * step (n * h) (t - a) ∂μ
    rw [integral_finsetSum _ (fun n _ => hfi n), ← Finset.sum_sub_distrib]
    simp_rw [integral_const_mul, ← mul_sub, step_balance hμ]
    have hn (n : ℕ) : 0 ≤ w n * (if (n : ℝ) * h ≤ t then
        μ.real (Ioi (t - n * h)) else 0) :=
      mul_nonneg (hw n) (by split <;> positivity)
    by_cases ht0 : 0 ≤ t
    · let n := ⌊t / h⌋₊
      have hm := mem_cell_floor hh ht0
      have hN : n ∈ Finset.range N := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht hh.le)))
      refine (hgc n t hm).trans ((?_ : c n ≤ w n * (if (n : ℝ) * h ≤ t then
        μ.real (Ioi (t - n * h)) else 0)).trans
        (Finset.single_le_sum (fun j _ => hn j) hN))
      rw [ite_eq_left hm.1]
      calc
        c n = w n * q := (div_mul_cancel₀ _ hqh.ne').symm
        _ ≤ w n * μ.real (Ioi (t - n * h)) := by
          apply mul_le_mul_of_nonneg_left
          · apply measureReal_mono (Ioi_subset_Ioi ?_)
            have hhi := hm.2
            change t ≤ ((n : ℝ) + 1) * h at hhi
            linarith
          · exact hw n
    · rw [hgn t (lt_of_not_ge ht0)]
      exact Finset.sum_nonneg fun n _ => hn n
  obtain ⟨K, hK⟩ := hyb T
  have he : y T - s T ≤ 0 := renewal_comparison hμ (hy.sub hsm)
    (fun t ht => by simp [hyn t ht, hsn t ht])
    (T := T) (K := K + ∑' n, w n)
    (fun t ht => (abs_sub _ _).trans
      (add_le_add (hK t ht) (by rw [abs_of_nonneg (hsb t).1]; exact (hsb t).2)))
    (fun t ht => by
      simp only [Pi.sub_apply]
      rw [integral_sub (integrable_past hy hyb hμ0 t) (hsi t)]
      linarith [hren t, hsuper t ht]) T le_rfl
  exact (sub_nonpos.mp he).trans (hsb T).2

private lemma past_integrable {f : ℝ → ℝ} (hf : Measurable f)
    (hfn : ∀ t < 0, f t = 0) {M : ℝ} (hb : ∀ t, |f t| ≤ M) (T : ℝ) :
    IntegrableOn f (Iic T) := by
  have hi : IntegrableOn f (Icc 0 T) :=
    Measure.integrableOn_of_bounded (by simp [Real.volume_Icc]) hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  rw [← integrable_indicator_iff measurableSet_Iic]
  rw [← integrable_indicator_iff measurableSet_Icc] at hi
  refine hi.congr (ae_of_all _ fun t => ?_)
  by_cases ht : 0 ≤ t
  · simp [indicator_apply, ht]
  · simp [indicator_apply, hfn t (lt_of_not_ge ht)]

private lemma shift_past_indicator (f : ℝ → ℝ) (T a : ℝ) :
    (Iic T).indicator (fun t => f (t - a)) =
      fun t => (Iic (T - a)).indicator f (t - a) := by
  funext t
  simp [indicator_apply]

private lemma integral_shift_past (f : ℝ → ℝ) (T a : ℝ) :
    (∫ t in Iic T, f (t - a)) = ∫ t in Iic (T - a), f t := by
  simp_rw [← integral_indicator measurableSet_Iic, shift_past_indicator]
  exact integral_sub_right_eq_self _ a

private lemma integrable_shift_past {f : ℝ → ℝ} {T a : ℝ}
    (hf : IntegrableOn f (Iic (T - a))) :
    IntegrableOn (fun t => f (t - a)) (Iic T) := by
  rw [← integrable_indicator_iff measurableSet_Iic, shift_past_indicator]
  exact ((integrable_indicator_iff measurableSet_Iic).2 hf).comp_sub_right a

private lemma integral_window_bound {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ t, |f t| ≤ M) (T a : ℝ) :
    |∫ t in Ioc (T - a) T, f t| ≤ M * max a 0 := by
  calc
    |∫ t in Ioc (T - a) T, f t| ≤ ∫ t in Ioc (T - a) T, |f t| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (T - a) T)) f)
    _ ≤ ∫ _ in Ioc (T - a) T, M := by
      have hfin : volume (Ioc (T - a) T) ≠ ∞ := by simp [Real.volume_Ioc]
      exact setIntegral_mono_on
        (Measure.integrableOn_of_bounded hfin (by simpa only [Real.norm_eq_abs] using
          hf.norm.aestronglyMeasurable)
          (ae_of_all _ fun x => by simpa using hb x))
        (integrableOn_const hfin) measurableSet_Ioc (fun t _ => hb t)
    _ = M * max a 0 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_sub_cancel, mul_comm]

private lemma integrable_prod_past {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (hfn : ∀ t < 0, f t = 0) {M : ℝ}
    (hb : ∀ t, f t ≤ M) (T : ℝ) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2)) ((volume.restrict (Iic T)).prod μ) := by
  have hi : ∀ s, IntegrableOn f (Iic s) :=
    past_integrable hf hfn (fun t => by rw [abs_of_nonneg (hf0 t)]; exact hb t)
  have hfm : Measurable (fun p : ℝ × ℝ => f (p.1 - p.2)) :=
    hf.comp (measurable_fst.sub measurable_snd)
  refine (integrable_prod_iff' hfm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun a => integrable_shift_past (hi (T - a)), ?_⟩
  apply (integrable_const (∫ t in Iic T, f t)).mono'
    hfm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  filter_upwards [hμ] with a ha
  simp_rw [Real.norm_of_nonneg (hf0 _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun t => hf0 (t - a)), integral_shift_past]
  exact setIntegral_mono_set (hi T) (ae_of_all _ hf0)
    (Eventually.of_forall (Iic_subset_Iic.mpr (sub_le_self T ha)))

/-- Integrating the renewal difference up to `T` leaves only the window of length `a`
at the right endpoint, averaged over interarrival times `a`. -/
private lemma integral_past_balance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (hfn : ∀ t < 0, f t = 0) {M : ℝ}
    (hb : ∀ t, f t ≤ M) (T : ℝ) :
    (∫ t in Iic T, (f t - ∫ a, f (t - a) ∂μ)) =
      ∫ a, (∫ t in Ioc (T - a) T, f t) ∂μ := by
  have hi : ∀ s, IntegrableOn f (Iic s) :=
    past_integrable hf hfn (fun t => by rw [abs_of_nonneg (hf0 t)]; exact hb t)
  have hp := integrable_prod_past hμ hf hf0 hfn hb T
  rw [integral_sub (hi T) hp.integral_prod_left,
    integral_integral_swap (f := fun t a => f (t - a)) hp]
  have hc : (∫ _ : ℝ, (∫ t in Iic T, f t) ∂μ) = ∫ t in Iic T, f t := by simp
  rw [← hc, ← integral_sub (integrable_const (∫ t in Iic T, f t)) hp.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [hμ] with a ha
  have hs : T - a ≤ T := sub_le_self T ha
  rw [integral_shift_past]
  conv_lhs =>
    lhs
    rw [← Iic_union_Ioc_eq_Iic hs,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hi (T - a))
        ((hi T).mono_set Ioc_subset_Iic_self)]
  ring

/-- The squared translation differences have finite integral in time for almost every
interarrival time. This follows by integrating the squared renewal equation. -/
private lemma renewal_square_differences {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) {y g : ℝ → ℝ} (hy : Measurable y)
    (hyn : ∀ t < 0, y t = 0) {M : ℝ} (hb : ∀ t, 0 ≤ y t ∧ y t ≤ M)
    (hg : Measurable g) (hgi : Integrable g)
    (hren : ∀ t, y t = g t + ∫ a, y (t - a) ∂μ) :
    ∀ᵐ a ∂μ, Integrable (fun t => (y (t - a) - y t) ^ 2) := by
  let E : ℝ × ℝ → ℝ := fun p => (y (p.1 - p.2) - y p.1) ^ 2
  have hEm : Measurable E :=
    ((hy.comp (measurable_fst.sub measurable_snd)).sub (hy.comp measurable_fst)).pow_const _
  have hE0 (p : ℝ × ℝ) : 0 ≤ E p := sq_nonneg _
  have hEi (t : ℝ) : Integrable (fun a => E (t, a)) μ := by
    apply (integrable_const (M ^ 2)).mono'
    · exact (hEm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (hE0 _)]
        dsimp [E]
        have hl : 0 ≤ M - (y (t - a) - y t) := by linarith [(hb (t - a)).2, (hb t).1]
        have hr : 0 ≤ M + (y (t - a) - y t) := by linarith [(hb t).2, (hb (t - a)).1]
        nlinarith [mul_nonneg hl hr]
  have hyi (t : ℝ) : Integrable (fun a => y (t - a)) μ :=
    integrable_past hy (fun _ => ⟨M, fun t _ => by
      rw [abs_of_nonneg (hb t).1]; exact (hb t).2⟩) hμ t
  have hy2m : Measurable (fun t => y t ^ 2) := hy.pow_const _
  have hy2n : ∀ t < 0, y t ^ 2 = 0 := fun t ht => by simp [hyn t ht]
  have hy2b (t : ℝ) : y t ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hb t).1 (hb t).2 _
  have hy2i (t : ℝ) : Integrable (fun a => y (t - a) ^ 2) μ :=
    (integrable_const (M ^ 2)).mono'
      (hy2m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy2b _)
  have heq (t : ℝ) :
      (∫ a, E (t, a) ∂μ) = 2 * y t * g t - (y t ^ 2 - ∫ a, y (t - a) ^ 2 ∂μ) := by
    calc
      (∫ a, E (t, a) ∂μ) = ∫ a, y (t - a) ^ 2 + (y t ^ 2 - (2 * y t) * y (t - a)) ∂μ := by
        apply integral_congr_ae (ae_of_all _ fun a => ?_)
        dsimp [E]
        ring
      _ = _ := by
        have h1 := integrable_const (μ := μ) (y t ^ 2)
        have h2 := (hyi t).const_mul (2 * y t)
        have h12 : Integrable (fun a => y t ^ 2 - 2 * y t * y (t - a)) μ := h1.sub' h2
        rw [integral_add (hy2i t) h12, integral_sub h1 h2, integral_const_mul]
        have hconst : (∫ _ : ℝ, y t ^ 2 ∂μ) = y t ^ 2 := by simp
        rw [hconst]
        have h := hren t
        linear_combination (2 * y t) * h
  have hmul : Integrable (fun t => 2 * y t * g t) := by
    refine (hgi.norm.const_mul (2 * M)).mono' (by
      exact ((hy.const_mul 2).mul hg).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (hb t).1)]
    gcongr
    exact (hb t).2
  have hdiff (T : ℝ) : IntegrableOn (fun t => y t ^ 2 - ∫ a, y (t - a) ^ 2 ∂μ) (Iic T) :=
    (past_integrable hy2m hy2n (fun t => by rw [abs_of_nonneg (sq_nonneg _)]; exact hy2b t) T).sub
      (integrable_prod_past hμ hy2m (fun _ => sq_nonneg _) hy2n hy2b T).integral_prod_left
  have hEint : Integrable (fun t => ∫ a, E (t, a) ∂μ) := by
    have hcover := aecover_Iic (μ := volume) (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae (∫ t, ‖2 * y t * g t‖)
    · intro T
      simp_rw [heq]
      exact hmul.integrableOn.sub (hdiff T)
    · exact ae_of_all _ fun t => integral_nonneg fun a => hE0 (t, a)
    · apply Eventually.of_forall
      intro T
      simp_rw [heq]
      change (∫ t in Iic T, (2 * y t * g t - (y t ^ 2 - ∫ a, y (t - a) ^ 2 ∂μ))) ≤ _
      rw [integral_sub hmul.integrableOn (hdiff T),
        integral_past_balance hμ hy2m (fun _ => sq_nonneg _) hy2n hy2b T]
      have hn : 0 ≤ ∫ a, (∫ t in Ioc (T - a) T, y t ^ 2) ∂μ :=
        integral_nonneg fun a => integral_nonneg fun t => sq_nonneg _
      refine (sub_le_self _ hn).trans ((le_abs_self _).trans ?_)
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hmul.norm (ae_of_all _ fun _ => norm_nonneg _))
  have hp : Integrable E (volume.prod μ) := by
    refine (integrable_prod_iff hEm.aestronglyMeasurable).2 ⟨ae_of_all _ hEi, ?_⟩
    simpa only [Real.norm_of_nonneg (hE0 _)] using hEint
  exact hp.prod_left_ae

private lemma tendsto_integral_norm_translate {k : ℝ → ℝ} (hk : Integrable k) :
    Tendsto (fun s : ℝ => ∫ a, ‖k (a + s) - k a‖) (𝓝 0) (𝓝 0) := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hLp : MemLp k 1 volume := memLp_one_iff_integrable.mpr hk
  let K : Lp ℝ 1 (volume : Measure ℝ) := hLp.toLp k
  have hc : Continuous (fun s : ℝ => DomAddAct.mk s +ᵥ K) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have ht : Tendsto (fun s : ℝ => edist (DomAddAct.mk s +ᵥ K) K) (𝓝 0) (𝓝 0) := by
    simpa only [DomAddAct.mk_zero, zero_vadd, edist_self] using
      (hc.edist (continuous_const : Continuous fun _ : ℝ => K)).tendsto (0 : ℝ)
  have he (s : ℝ) :
      (edist (DomAddAct.mk s +ᵥ K) K).toReal = ∫ a, ‖k (a + s) - k a‖ := by
    change (edist (DomAddAct.mk s +ᵥ hLp.toLp k) (hLp.toLp k)).toReal = _
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    have hi : Integrable (fun a => k (a + s) - k a) := (hk.comp_add_right s).sub hk
    change (eLpNorm (fun a => k (s + a) - k a) 1 volume).toReal = _
    simp_rw [add_comm s]
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  simpa only [Function.comp_def, he, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- Convolving a bounded measurable function with an integrable density gives a uniformly
continuous function. -/
private lemma uniformContinuous_renewal_integral {k y : ℝ → ℝ} (hk : Integrable k)
    (hy : Measurable y) {M : ℝ} (hb : ∀ t, |y t| ≤ M) :
    UniformContinuous (fun t => ∫ a, k a * y (t - a)) := by
  have hi (s : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
      Integrable (fun a => f a * y (s - a)) := by
    have hm : Measurable (fun a => y (s - a)) := hy.comp (measurable_const.sub measurable_id)
    apply (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact ae_of_all _ fun a => by
      change ‖f a * y (s - a)‖ ≤ ‖f a‖ * M
      rw [norm_mul, Real.norm_eq_abs (y _)]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hbound (t s : ℝ) :
      |(∫ a, k a * y (t - a)) - (∫ a, k a * y (s - a))| ≤
        (∫ a, ‖k (a + (t - s)) - k a‖) * M := by
    have hs : (∫ a, k a * y (t - a)) = ∫ a, k (a + (t - s)) * y (s - a) := by
      rw [← integral_add_right_eq_self (fun a => k a * y (t - a)) (t - s)]
      congr 1
      funext a
      rw [show t - (a + (t - s)) = s - a by ring]
    rw [hs, ← integral_sub (hi s (hk.comp_add_right (t - s))) (hi s hk)]
    simp_rw [← sub_mul]
    have hd := (hk.comp_add_right (t - s)).sub hk
    calc
      _ ≤ ∫ a, ‖(k (a + (t - s)) - k a) * y (s - a)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ a, ‖k (a + (t - s)) - k a‖ * M := by
        apply integral_mono (hi s hd).norm (hd.norm.mul_const M)
        intro a
        change ‖(k (a + (t - s)) - k a) * y (s - a)‖ ≤ ‖k (a + (t - s)) - k a‖ * M
        rw [norm_mul, Real.norm_eq_abs (y _)]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
      _ = _ := integral_mul_const _ _
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hlim := (tendsto_integral_norm_translate hk).mul_const M
  rw [zero_mul, Metric.tendsto_nhds] at hlim
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp (hlim ε hε)
  refine ⟨δ, hδ, fun {t s} hts => ?_⟩
  have h := hclose (y := t - s) (by simpa only [Real.dist_eq, sub_zero] using hts)
  rw [Real.dist_eq] at *
  exact (hbound t s).trans_lt (by simpa only [sub_zero] using (le_abs_self _).trans_lt h)

private def uniformlyContinuousAtInfinity (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ T, ∀ t ≥ T, ∀ s ≥ T, |t - s| < δ → |f t - f s| < ε

private lemma uniformlyContinuousAtInfinity_add {v g : ℝ → ℝ}
    (hv : UniformContinuous v) (hg : Tendsto g atTop (𝓝 0)) :
    uniformlyContinuousAtInfinity (fun t => v t + g t) := by
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp hv (ε / 3) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hg (ε / 3) (by positivity))
  refine ⟨δ, hd, T, fun t ht s hs hts => ?_⟩
  have h1 := hδ (a := t) (b := s) (by simpa only [Real.dist_eq] using hts)
  have h2 := hT t ht
  have h3 := hT s hs
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3
  rw [show v t + g t - (v s + g s) = (v t - v s) + (g t - g s) by ring]
  exact (abs_add_le ..).trans_lt (by linarith [abs_sub (g t) (g s)])

private lemma tendsto_zero_of_integrable_square {f : ℝ → ℝ}
    (hf : uniformlyContinuousAtInfinity f) (hi : Integrable (fun t => f t ^ 2)) :
    Tendsto f atTop (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => ∫ x in Ioi t, f x ^ 2) atTop (𝓝 0) := by
    have he : (⋂ t : ℝ, Ioi t) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun h => (lt_irrefl x) (h x)
    simpa only [he, Measure.restrict_empty, integral_zero_measure] using
      tendsto_setIntegral_of_antitone (s := fun t : ℝ => Ioi t) (fun _ => measurableSet_Ioi)
        (fun _ _ h => Ioi_subset_Ioi h) ⟨0, hi.integrableOn⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, T, hT⟩ := hf (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop T, hv.eventually_lt_const
    (show 0 < (ε / 2) ^ 2 * (δ / 2) by positivity)] with t ht hsmall
  rw [Real.dist_eq, sub_zero]
  by_contra! hfail
  have hδ : t ≤ t + δ / 2 := by linarith
  have hlow : (∫ _ in Ioc t (t + δ / 2), (ε / 2) ^ 2) ≤ ∫ x in Ioc t (t + δ / 2), f x ^ 2 := by
    apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      hi.integrableOn measurableSet_Ioc
    intro s hs
    have hclose := hT t ht s (ht.trans hs.1.le) (by
      rw [abs_of_nonpos (by linarith [hs.1])]
      linarith [hs.2])
    have hab : ε / 2 ≤ |f s| := by linarith [abs_sub_abs_le_abs_sub (f t) (f s)]
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ ε / 2) hab 2
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ] at hlow
  have hup := setIntegral_mono_set hi.integrableOn (ae_of_all _ fun x => sq_nonneg (f x))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc t (t + δ / 2) ⊆ Ioi t))
  linarith [hlow.trans_lt (hup.trans_lt hsmall)]

/-- The shifts along which the solution changes by a quantity tending to zero form
an additive subgroup. The density of the interarrival law makes it dense. -/
private lemma tendsto_shift_difference {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {y : ℝ → ℝ} (hy : uniformlyContinuousAtInfinity y)
    (henergy : ∀ᵐ a ∂μ, Integrable (fun t => (y (t - a) - y t) ^ 2)) (a : ℝ) :
    Tendsto (fun t => y (t - a) - y t) atTop (𝓝 0) := by
  have hshift (a : ℝ) : Tendsto (fun t : ℝ => t - a) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-a) (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  let D : AddSubgroup ℝ :=
    { carrier := {b | Tendsto (fun t => y (t - b) - y t) atTop (𝓝 0)}
      zero_mem' := by change Tendsto (fun t => y (t - 0) - y t) atTop (𝓝 0); simp
      add_mem' := by
        intro b c hb hc
        change Tendsto (fun t => y (t - b) - y t) atTop (𝓝 0) at hb
        change Tendsto (fun t => y (t - c) - y t) atTop (𝓝 0) at hc
        change Tendsto (fun t => y (t - (b + c)) - y t) atTop (𝓝 0)
        simpa only [Function.comp_def, zero_add] using
          ((hb.comp (hshift c)).add hc).congr (fun t => by
            change y (t - c - b) - y (t - c) + (y (t - c) - y t) = y (t - (b + c)) - y t
            rw [show t - c - b = t - (b + c) by ring]
            ring)
      neg_mem' := by
        intro b hb
        change Tendsto (fun t => y (t - b) - y t) atTop (𝓝 0) at hb
        change Tendsto (fun t => y (t - -b) - y t) atTop (𝓝 0)
        simpa only [Function.comp_def, neg_zero] using
          ((hb.comp (hshift (-b))).neg).congr (fun t => by
            change -(y (t - -b - b) - y (t - -b)) = y (t - -b) - y t
            rw [show t - -b - b = t by ring]
            ring) }
  have hD : ∀ᵐ b ∂μ, b ∈ D := henergy.mono fun b hb => by
    apply tendsto_zero_of_integrable_square _ hb
    intro ε hε
    obtain ⟨δ, hd, T, hT⟩ := hy (ε / 2) (by positivity)
    refine ⟨δ, hd, max T (T + b), fun t ht s hs hts => ?_⟩
    have h1 := hT t ((le_max_left _ _).trans ht) s ((le_max_left _ _).trans hs) hts
    have h2 := hT (t - b) (by linarith [(le_max_right T (T + b)).trans ht])
      (s - b) (by linarith [(le_max_right T (T + b)).trans hs])
      (by rwa [show t - b - (s - b) = t - s by ring])
    rw [show y (t - b) - y t - (y (s - b) - y s) =
      (y (t - b) - y (s - b)) - (y t - y s) by ring]
    have hab := abs_sub_le (y (t - b) - y (s - b)) 0 (y t - y s)
    rw [sub_zero, zero_sub, abs_neg] at hab
    linarith
  have hdense : Dense (D : Set ℝ) := by
    rcases D.dense_or_isCyclic with hd | hc
    · exact hd
    · obtain ⟨b, hb⟩ := hc.exists_zsmul_surjective
      have hcount : (D : Set ℝ).Countable := by
        refine (countable_range fun n : ℤ => ((n • b : D) : ℝ)).mono ?_
        intro x hx
        obtain ⟨n, hn⟩ := hb ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
      have hn : μ (D : Set ℝ) = 0 := hμ (hcount.measure_zero volume)
      have hDn : ∀ᵐ b ∂μ, b ∉ D := by
        rw [ae_iff, show {b | ¬ b ∉ D} = (D : Set ℝ) by ext b; simp]
        exact hn
      exact False.elim ((hD.and hDn).exists.elim fun _ hx => hx.2 hx.1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, T, hT⟩ := hy (ε / 2) (by positivity)
  obtain ⟨b, hb, hba⟩ := Metric.mem_closure_iff.mp (hdense a) δ hδ
  change Tendsto (fun t => y (t - b) - y t) atTop (𝓝 0) at hb
  filter_upwards [(hshift a).eventually_ge_atTop T, (hshift b).eventually_ge_atTop T,
    Metric.tendsto_nhds.mp hb (ε / 2) (by positivity)] with t ha' hb' hsmall
  simp only [Real.dist_eq, sub_zero] at hba hsmall ⊢
  have hclose := hT (t - a) ha' (t - b) hb' (by
    rwa [show t - a - (t - b) = b - a by ring, abs_sub_comm b a])
  exact (abs_sub_le _ (y (t - b)) _).trans_lt (by linarith)

/-- The integrated equation identifies the limiting constant by averaging the solution on
windows with length distributed as the interarrival time. -/
private lemma tendsto_of_renewal_balance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, 0 < a) (hmean : Integrable (id : ℝ → ℝ) μ)
    {y g : ℝ → ℝ} (hy : Measurable y) (hyn : ∀ t < 0, y t = 0)
    {M : ℝ} (hb : ∀ t, 0 ≤ y t ∧ y t ≤ M) (hgi : Integrable g)
    (hren : ∀ t, y t = g t + ∫ a, y (t - a) ∂μ)
    (hshift : ∀ a, Tendsto (fun t => y (t - a) - y t) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 ((∫ t, g t) / ∫ a, a ∂μ)) := by
  let W (T a : ℝ) := ∫ x in Ioc 0 a, (y (T - x) - y T)
  have hm : 0 < ∫ a, a ∂μ := by
    have hμ0 : ∀ᵐ a ∂μ, 0 ≤ a := hμ.mono fun _ ha => ha.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hμ0) ?_
    intro hz
    have hz' := (integral_eq_zero_iff_of_nonneg_ae hμ0 hmean).mp hz.symm
    exact (hμ.and hz').exists.elim fun _ ha => ha.1.ne' ha.2
  have hWm (T : ℝ) : Measurable (W T) := by
    let S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioc 0 p.1}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    let F (p : ℝ × ℝ) := y (T - p.2) - y T
    have hF : Measurable F := (hy.comp (measurable_const.sub measurable_snd)).sub_const _
    have hi := (hF.indicator hS).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))
    have he : W T = fun a => ∫ x, S.indicator F (a, x) := by
      funext a
      change (∫ x in Ioc 0 a, y (T - x) - y T) = _
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    rw [he]
    exact hi.measurable
  have hdiffm (T : ℝ) : Measurable (fun x => y (T - x) - y T) :=
    (hy.comp (measurable_const.sub measurable_id)).sub_const _
  have hdiffb (T x : ℝ) : |y (T - x) - y T| ≤ 2 * M := by
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hb (T - x)).1, abs_of_nonneg (hb T).1]
      linarith [(hb (T - x)).2, (hb T).2])
  have hWb (T a : ℝ) (ha : 0 ≤ a) : ‖W T a‖ ≤ (2 * M) * a := by
    simpa only [W, Real.norm_eq_abs, sub_self, max_eq_left ha] using
      integral_window_bound (hdiffm T) (hdiffb T) a a
  have hWi (T : ℝ) : Integrable (W T) μ :=
    (hmean.const_mul (2 * M)).mono' (hWm T).aestronglyMeasurable
      (hμ.mono fun a ha => hWb T a ha.le)
  have hW0 (a : ℝ) : Tendsto (fun T => W T a) atTop (𝓝 0) := by
    have hi : Integrable (fun _ : ℝ => 2 * M) (volume.restrict (Ioc 0 a)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    simpa only [W, integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc 0 a)) (fun _ => 2 * M)
      (Eventually.of_forall fun T => (hdiffm T).aestronglyMeasurable)
      (Eventually.of_forall fun T => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hdiffb T x)
      hi (ae_of_all _ hshift)
  have hWlim : Tendsto (fun T => ∫ a, W T a ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun a => (2 * M) * a)
      (Eventually.of_forall fun T => (hWm T).aestronglyMeasurable)
      (Eventually.of_forall fun T => hμ.mono fun a ha => hWb T a ha.le)
      (hmean.const_mul _) (ae_of_all _ hW0)
  have he (T a : ℝ) (ha : 0 ≤ a) :
      (∫ t in Ioc (T - a) T, y t) = W T a + y T * a := by
    have hyi : IntegrableOn (fun x => y (T - x)) (Ioc 0 a) :=
      Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
        (hy.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb (T - x)).1]; exact (hb _).2)
    have hs : (∫ x in Ioc 0 a, y (T - x)) = ∫ t in Ioc (T - a) T, y t := by
      rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_sub_left,
        sub_zero, intervalIntegral.integral_of_le (sub_le_self T ha)]
    change _ = (∫ x in Ioc 0 a, (y (T - x) - y T)) + y T * a
    rw [integral_sub hyi (integrableOn_const (by simp [Real.volume_Ioc])), hs,
      setIntegral_const, Real.volume_real_Ioc_of_le ha, sub_zero, smul_eq_mul]
    ring
  have hbal (T : ℝ) : (∫ t in Iic T, g t) = (∫ a, W T a ∂μ) + y T * ∫ a, a ∂μ := by
    calc
      (∫ t in Iic T, g t) = ∫ t in Iic T, (y t - ∫ a, y (t - a) ∂μ) := by
        apply integral_congr_ae (ae_of_all _ fun t => ?_)
        linarith [hren t]
      _ = ∫ a, (∫ t in Ioc (T - a) T, y t) ∂μ :=
        integral_past_balance (hμ.mono fun _ ha => ha.le) hy (fun t => (hb t).1)
          hyn (fun t => (hb t).2) T
      _ = _ := by
        have hi : Integrable (fun a => y T * a) μ := hmean.const_mul (y T)
        rw [← integral_const_mul, ← integral_add (hWi T) hi]
        exact integral_congr_ae (hμ.mono fun a ha => he T a ha.le)
  have hcover := aecover_Iic (μ := volume) (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hg := hcover.integral_tendsto_of_countably_generated hgi
  have hl := (hg.sub hWlim).div_const (∫ a, a ∂μ)
  rw [sub_zero] at hl
  refine hl.congr fun T => (div_eq_iff hm.ne').2 ?_
  change (∫ t in Iic T, g t) - (∫ a, W T a ∂μ) = y T * ∫ a, a ∂μ
  linarith [hbal T]

private lemma integral_density {k : ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ a, 0 ≤ k a)
    (f : ℝ → ℝ) :
    ∫ a, f a ∂(volume.withDensity fun a => ENNReal.ofReal (k a)) = ∫ a, k a * f a := by
  rw [show (fun a => ENNReal.ofReal (k a)) = fun a => ((k a).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hk.real_toNNReal]
  congr 1
  funext a
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hk0 a)]

private lemma tendsto_renewal_density {k y g : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ a, 0 ≤ k a) (hkn : ∀ a < 0, k a = 0)
    (hk1 : ∫ a, k a = 1) (hkm : Integrable (fun a => a * k a))
    (hy : Measurable y) (hyn : ∀ t < 0, y t = 0)
    (hyb : ∀ T, ∃ M, ∀ t ≤ T, |y t| ≤ M)
    (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (hgn : ∀ t < 0, g t = 0)
    (hdri : DirectlyRiemannIntegrable g) (hren : ∀ t, y t = g t + ∫ a, k a * y (t - a)) :
    Tendsto y atTop (𝓝 ((∫ t in Ioi 0, g t) / ∫ a, a * k a)) := by
  let μ := volume.withDensity fun a => ENNReal.ofReal (k a)
  have hki : Integrable k := integrable_of_integral_eq_one hk1
  have : IsProbabilityMeasure μ := by
    constructor
    change (volume.withDensity fun a => ENNReal.ofReal (k a)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0), hk1, ENNReal.ofReal_one]
  have hμ : ∀ᵐ a ∂μ, 0 < a := by
    change ∀ᵐ a ∂(volume.withDensity fun a => ENNReal.ofReal (k a)), 0 < a
    rw [ae_withDensity_iff hk.ennreal_ofReal]
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with a ha
    intro hn
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hn (by simp [hkn a h]))) ha.symm
  have hmean : Integrable (id : ℝ → ℝ) μ := by
    change Integrable (id : ℝ → ℝ) (volume.withDensity fun a => ((k a).toNNReal : ℝ≥0∞))
    rw [integrable_withDensity_iff_integrable_smul hk.real_toNNReal]
    refine hkm.congr (ae_of_all _ fun a => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hk0 a), mul_comm]
  have he (t : ℝ) : y t = g t + ∫ a, y (t - a) ∂μ :=
    (hren t).trans (congrArg (g t + ·) (integral_density hk hk0 _).symm)
  obtain ⟨h, hh, htail⟩ := exists_positive_tail hμ
  obtain ⟨c, hc0, hc, hgc, hgi, hg0'⟩ := forcing_bounds hg hg0 hgn hdri hh
  obtain ⟨M, hM⟩ := renewal_bounded hμ hy hyn hyb hg0 hgn he hh htail hc0 hc hgc
  have huc := uniformContinuous_renewal_integral hki hy
    (fun t => by rw [abs_of_nonneg (hM t).1]; exact (hM t).2)
  have hyuc : uniformlyContinuousAtInfinity y := by
    have h := uniformlyContinuousAtInfinity_add huc hg0'
    convert h using 1
    funext t
    rw [hren t, add_comm]
  have henergy := renewal_square_differences (hμ.mono fun _ ha => ha.le) hy hyn hM hg hgi he
  have hs := tendsto_shift_difference (withDensity_absolutelyContinuous _ _) hyuc henergy
  have h := tendsto_of_renewal_balance hμ hmean hy hyn hM hgi he hs
  have hgfull : (∫ t, g t) = ∫ t in Ioi 0, g t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
    rcases lt_or_gt_of_ne ht with hn | hp
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from not_lt_of_ge hn.le), hgn t hn]
    · rw [indicator_of_mem hp]
  simpa only [hgfull, μ, integral_density hk hk0, mul_comm (k _) _] using h

/-- **Sharpe–Lotka–Feller renewal theorem** (Feller 1941; Franco, Gyllenberg and Diekmann 2021,
Theorem 5.4). Let the net maternity function `φ` be measurable, nonnegative and zero on
`(-∞, 0)`, let `r` be a real root of the characteristic equation `∫ e^{-ra} φ(a) da = 1` (this
forces `a ↦ e^{-ra} φ(a)` to be integrable), and let the mean age at childbearing in the stable
population, `μ_r = ∫ a e^{-ra} φ(a) da`, be finite. Let the forcing `G` be measurable,
nonnegative and zero on `(-∞, 0)`, with `e^{-rt} G(t)` directly Riemann integrable. Let `B`
solve the renewal equation `B(t) = G(t) + ∫ B(t - a) φ(a) da` for every real `t`, where `B` is
measurable and zero on `(-∞, 0)` (so the integral runs over `[0, t]`) and `e^{-rt} B(t)` is
bounded on every half-line `(-∞, T]`. Then `e^{-rt} B(t) → (∫_0^∞ e^{-rs} G(s) ds) / μ_r` as
`t → ∞`.

Sources: Franco, Gyllenberg and Diekmann (2021), Definition 5.3, Theorem 5.4 and the proof of
Theorem 3.13; Feller (1941). -/
public theorem tendsto_exp_neg_mul_births (φ : ℝ → ℝ) (hφm : Measurable φ)
    (hφ0 : ∀ a, 0 ≤ φ a) (hφneg : ∀ a < 0, φ a = 0) (r : ℝ)
    (hr : ∫ a, exp (-(r * a)) * φ a = 1)
    (hmean : Integrable (fun a => a * (exp (-(r * a)) * φ a)))
    (B G : ℝ → ℝ) (hren : ∀ t, B t = G t + ∫ a, B (t - a) * φ a)
    (hGm : Measurable G) (hG0 : ∀ t, 0 ≤ G t) (hGneg : ∀ t < 0, G t = 0)
    (hGdri : DirectlyRiemannIntegrable (fun t => exp (-(r * t)) * G t))
    (hBm : Measurable B) (hBneg : ∀ t < 0, B t = 0)
    (hBbdd : ∀ T, ∃ M, ∀ t ≤ T, |exp (-(r * t)) * B t| ≤ M) :
    Tendsto (fun t => exp (-(r * t)) * B t) atTop
      (𝓝 ((∫ s in Ioi 0, exp (-(r * s)) * G s) / ∫ a, a * (exp (-(r * a)) * φ a)))
 := by
  let k : ℝ → ℝ := fun a => exp (-(r * a)) * φ a
  let y : ℝ → ℝ := fun t => exp (-(r * t)) * B t
  let g : ℝ → ℝ := fun t => exp (-(r * t)) * G t
  have hm : Measurable (fun t => exp (-(r * t))) := by fun_prop
  have he (t : ℝ) : y t = g t + ∫ a, k a * y (t - a) := by
    have hi : (∫ a, k a * y (t - a)) = ∫ a, exp (-(r * t)) * (B (t - a) * φ a) := by
      apply integral_congr_ae (ae_of_all _ fun a => ?_)
      dsimp [k, y]
      calc
        _ = (exp (-(r * a)) * exp (-(r * (t - a)))) * (B (t - a) * φ a) := by ring
        _ = _ := by rw [← exp_add, show -(r * a) + -(r * (t - a)) = -(r * t) by ring]
    rw [hi, integral_const_mul]
    change exp (-(r * t)) * B t = _
    rw [hren t, mul_add]
  exact tendsto_renewal_density (k := k) (y := y) (g := g)
    (hm.mul hφm) (fun a => mul_nonneg (exp_pos _).le (hφ0 a))
    (fun a ha => by simp [k, hφneg a ha]) hr hmean (hm.mul hBm)
    (fun t ht => by simp [y, hBneg t ht]) hBbdd (hm.mul hGm)
    (fun t => mul_nonneg (exp_pos _).le (hG0 t))
    (fun t ht => by simp [g, hGneg t ht]) hGdri he

end WantedExt.Biology.Ecology.SharpeLotkaFellerRenewalWanted
