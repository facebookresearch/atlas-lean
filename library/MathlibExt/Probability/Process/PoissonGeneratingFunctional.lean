/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# The generating functional of marked Poisson arrivals

Let `T` be i.i.d. exponential interarrival times of rate `r > 0`, with arrival times
`S j = PoissonProcess.arrivalTime T j` and counting process `N = PoissonProcess.count T`.
`PoissonProcess.setLIntegral_prod_arrivalTime` gives, on each event `{N t = n}`, the expectation
of `∏_{j ≤ n} g (S j)` for a continuous `g ≥ 0`. This file gives the expectation of
`∏_{j ≤ N t} g (S j)` on the whole space, for a measurable `g` with values in `[0, 1]`, and its
version for arrivals that carry i.i.d. marks independent of them.

## Main results

* `PoissonProcess.lintegral_prod_arrivalTime`: `E[∏_{j ≤ N t} g (S j)] = exp (-r ∫_0^t (1 - g))`.
* `PoissonProcess.lintegral_prod_arrivalTime_mark`, `PoissonProcess.integral_prod_arrivalTime_mark`:
  for i.i.d. marks `F j` of law `ρ`, independent of the arrivals,
  `E[∏_{j ≤ N t} g (S j, F j)] = exp (-r ∫_0^t (1 - ∫ g (s, x) ρ(dx)) ds)`.
* `PoissonProcess.ae_finite_arrivals`: almost surely, finitely many arrivals happen in a bounded
  time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory.PoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- The arrival times of measurable interarrival times are measurable.
theorem measurable_arrivalTime {T : ℕ → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (n : ℕ) :
    Measurable (arrivalTime T n) := by
  change Measurable fun ω ↦ ∑ i ∈ Finset.range n, T i ω
  exact Finset.measurable_sum _ fun i _ ↦ hT i

-- The counting process of measurable interarrival times is jointly measurable in the time and the
-- outcome.
theorem measurable_uncurry_count {T : ℕ → Ω → ℝ} (hT : ∀ i, Measurable (T i)) :
    Measurable (Function.uncurry (count T)) := by
  change Measurable fun p : ℝ≥0 × Ω ↦ {n | arrivalTime T (n + 1) p.2 ≤ p.1}.ncard
  refine measurable_ncard.comp ?_
  refine Measurable.of_mem fun n ↦ ?_
  exact measurableSet_setOfPred.mp (measurableSet_le
    ((measurable_arrivalTime hT (n + 1)).comp measurable_snd)
    (measurable_coe_nnreal_real.comp measurable_fst))

theorem measurable_count {T : ℕ → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (t : ℝ≥0) :
    Measurable (count T t) :=
  (measurable_uncurry_count hT).of_uncurry_left

-- Almost surely, finitely many arrivals of i.i.d. exponential interarrival times happen in a
-- bounded time.
theorem ae_finite_arrivals {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, {n | arrivalTime T (n + 1) ω ≤ t}.Finite := by
  filter_upwards [ae_count_monotone hr hT hind, ae_interarrival_pos hr hT] with ω hmono hpos t
  have hsm := arrivalTime_strictMono hpos
  by_contra hinf
  have h1 : arrivalTime T 1 ω ≤ t := by
    by_contra hlt
    refine hinf ((Set.finite_empty).subset fun n hn ↦ hlt ?_)
    exact (hsm.monotone (by omega)).trans hn
  have h0 : 0 ≤ arrivalTime T 1 ω := by
    have := hsm.monotone (Nat.zero_le 1)
    simpa using this
  have hle := hmono (show (⟨arrivalTime T 1 ω, h0⟩ : ℝ≥0) ≤ t.toNNReal from
    h1.trans (Real.le_coe_toNNReal t))
  have hc : 1 ≤ count T ⟨arrivalTime T 1 ω, h0⟩ ω := (isLeast_count_arrivalTime hpos 1).1
  have hz : count T t.toNNReal ω = 0 := by
    refine count_eq_zero_of_infinite T _ ω ?_
    rwa [Real.coe_toNNReal _ (h0.trans h1)]
  simp only [hz] at hle
  omega

-- For nonnegative interarrival times with finitely many arrivals by time `t`, the arrivals counted
-- at time `t` are those that happen by time `t`.
theorem lt_count_iff {T : ℕ → Ω → ℝ} {ω : Ω} (hT : ∀ i, 0 ≤ T i ω) {t : ℝ≥0}
    (hfin : {n | arrivalTime T (n + 1) ω ≤ t}.Finite) {j : ℕ} :
    j < count T t ω ↔ arrivalTime T (j + 1) ω ≤ t := by
  refine ⟨arrivalTime_le_of_lt_count hT, fun hj ↦ ?_⟩
  have hsub : Iio (j + 1) ⊆ {n | arrivalTime T (n + 1) ω ≤ t} := fun k hk ↦
    (arrivalTime_mono T ω hT (by have : k < j + 1 := hk; omega)).trans hj
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_Iio_nat] at this
  exact this

-- A product over a random initial segment of `ℕ` is a measurable function of the factors and of
-- the length of the segment.
private lemma measurable_prod_range :
    Measurable fun p : ℕ × (ℕ → ℝ≥0∞) ↦ ∏ j ∈ Finset.range p.1, p.2 j :=
  measurable_from_prod_countable_right fun n ↦ by
    change Measurable fun y : ℕ → ℝ≥0∞ ↦ ∏ j ∈ Finset.range n, y j
    exact Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply j

-- The product of a measurable function over the marked arrivals up to time `t` is jointly
-- measurable in `t` and the outcome.
theorem measurable_prod_arrivalTime_mark {E : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ}
    {F : ℕ → Ω → E} (hT : ∀ i, Measurable (T i)) (hF : ∀ i, Measurable (F i))
    {h : ℝ → E → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    Measurable fun p : ℝ≥0 × Ω ↦
      ∏ j ∈ Finset.range (count T p.1 p.2), h (arrivalTime T (j + 1) p.2) (F j p.2) := by
  have hf : Measurable fun (p : ℝ≥0 × Ω) (j : ℕ) ↦ h (arrivalTime T (j + 1) p.2) (F j p.2) :=
    measurable_pi_iff.2 fun j ↦ hh.comp
      (((measurable_arrivalTime hT (j + 1)).comp measurable_snd).prodMk
        ((hF j).comp measurable_snd))
  exact measurable_prod_range.comp ((measurable_uncurry_count hT).prodMk hf)

private lemma aemeasurable_arrivalTime {T : ℕ → Ω → ℝ} (hT : ∀ i, AEMeasurable (T i) P) (n : ℕ) :
    AEMeasurable (arrivalTime T n) P := by
  change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) P
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hT i

private lemma aemeasurable_prod_arrivalTime {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ ∏ j ∈ Finset.range (count T t ω), g (arrivalTime T (j + 1) ω)) P :=
  measurable_prod_range.comp_aemeasurable
    ((hasLaw_count hr hT hind t).aemeasurable.prodMk
      (aemeasurable_pi_iff.2 fun j ↦ hg.comp_aemeasurable
        (aemeasurable_arrivalTime (fun i ↦ (hT i).aemeasurable) (j + 1))))

-- The generating functional of the arrival times for a continuous function.
private lemma lintegral_prod_arrivalTime_of_continuous {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) (t : ℝ≥0) :
    ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω), ENNReal.ofReal (g (arrivalTime T (j + 1) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - g s)))) := by
  have hN : AEMeasurable (count T t) P := (hasLaw_count hr hT hind t).aemeasurable
  have hU : (⋃ n, count T t ⁻¹' {n}) = univ := by ext ω; simp
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion₀
    (fun n ↦ hN.nullMeasurableSet_preimage (measurableSet_singleton n))
    (fun i j hij ↦ Disjoint.aedisjoint (Set.disjoint_left.2 fun ω hi hj ↦
      hij ((show count T t ω = i from hi).symm.trans hj)))]
  have hterm : ∀ n : ℕ, ∫⁻ ω in count T t ⁻¹' {n},
      ∏ j ∈ Finset.range (count T t ω), ENNReal.ofReal (g (arrivalTime T (j + 1) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(r * t)) * ((r * ∫ s in (0 : ℝ)..t, g s) ^ n /
        (n.factorial : ℝ))) := by
    intro n
    have hG := setLIntegral_prod_arrivalTime hr hT hind hg hg0 t n
    rw [show Real.exp (-(r * t)) * ((r * ∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(r * t)) * r ^ n * (∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ) by
        rw [mul_pow]; ring, ← hG]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem₀ (hN.nullMeasurableSet_preimage (measurableSet_singleton n))]
      with ω hω
    rw [show count T t ω = n from hω, Finset.prod_range]
  simp_rw [hterm]
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ hg0 s
  have hexp : HasSum (fun n : ℕ ↦ (r * ∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ))
      (Real.exp (r * ∫ s in (0 : ℝ)..t, g s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hsum := hexp.mul_left (Real.exp (-(r * t)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ← Real.exp_add]
  congr 2
  rw [intervalIntegral.integral_sub (by simp) (hg.intervalIntegrable _ _)]
  simp
  ring

-- The generating functional of the Poisson arrival times: for a measurable `g` with values in
-- `[0, 1]`, `E[∏_{j ≤ N t} g (S j)] = exp (-r ∫_0^t (1 - g))`.
theorem lintegral_prod_arrivalTime {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) {g : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) (t : ℝ≥0) :
    ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω), ENNReal.ofReal (g (arrivalTime T (j + 1) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - g s)))) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hP : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure
  have hgloc : LocallyIntegrable g volume := by
    refine (locallyIntegrable_const (1 : ℝ)).mono hg.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hg0 s)]
    simpa using hg1 s
  have hgint : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y ↦
    intervalIntegrable_iff.mpr <|
      (hgloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  set h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ with hh
  have hhpos : ∀ n, 0 < h n := fun n ↦ by positivity
  -- Averages of `g` over short intervals are continuous and converge to `g` almost everywhere.
  set G : ℕ → ℝ → ℝ := fun n x ↦ (h n)⁻¹ * ∫ s in x..(x + h n), g s with hG
  have hGeq : ∀ n x, G n x =
      (h n)⁻¹ * ((∫ s in (0 : ℝ)..(x + h n), g s) - ∫ s in (0 : ℝ)..x, g s) := fun n x ↦ by
    rw [hG]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (hgint _ _) (hgint _ _)]
  have hGc : ∀ n, Continuous (G n) := fun n ↦ by
    have hprim : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s :=
      intervalIntegral.continuous_primitive hgint 0
    rw [funext (hGeq n)]
    fun_prop
  have hG0 : ∀ n x, 0 ≤ G n x := fun n x ↦
    mul_nonneg (inv_nonneg.2 (hhpos n).le)
      (intervalIntegral.integral_nonneg (by linarith [hhpos n]) fun s _ ↦ hg0 s)
  have hG1 : ∀ n x, G n x ≤ 1 := fun n x ↦ by
    have hle : ∫ s in x..(x + h n), g s ≤ ∫ _ in x..(x + h n), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith [hhpos n]) (hgint _ _) (by simp)
        fun s _ ↦ hg1 s
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at hle
    calc G n x ≤ (h n)⁻¹ * h n := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hhpos n).le)
      _ = 1 := inv_mul_cancel₀ (hhpos n).ne'
  have hGlim : ∀ᵐ x : ℝ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)) := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hgloc] with x hx
    have hd := hasDerivAt_iff_tendsto_slope_zero.1 (hx 0)
    have hh0 : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [hh, one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n ↦ (hhpos n).ne'⟩
    refine (hd.comp hh0).congr fun n ↦ ?_
    simp [hGeq]
  -- Pass to the limit in the identity for continuous functions.
  have hS : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n ↦ G n (arrivalTime T (j + 1) ω)) atTop
      (𝓝 (g (arrivalTime T (j + 1) ω))) := by
    rw [ae_all_iff]
    intro j
    have hl := hasLaw_arrivalTime hr hT hind j
    refine ae_of_ae_map (p := fun x ↦ Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
      hl.aemeasurable ?_
    rw [hl.map_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le hGlim
  have hL : Tendsto (fun n ↦ ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
      ENNReal.ofReal (G n (arrivalTime T (j + 1) ω)) ∂P) atTop
      (𝓝 (∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
        ENNReal.ofReal (g (arrivalTime T (j + 1) ω)) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ 1)
      (fun n ↦ aemeasurable_prod_arrivalTime hr hT hind
        (ENNReal.measurable_ofReal.comp (hGc n).measurable) t)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (by simp) ?_
    · exact Finset.prod_le_one fun j _ ↦ ENNReal.ofReal_le_one.2 (hG1 n _)
    · filter_upwards [hS] with ω hω
      exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun j _ ↦ ENNReal.tendsto_ofReal (hω j))
        fun j _ ↦ ENNReal.ofReal_ne_top
  have hR : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - G n s)))))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - g s)))))) := by
    refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_)
    refine (Tendsto.const_mul _ ?_).neg
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun n ↦ (continuous_const.sub (hGc n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun s _ ↦ ?_) (by simp) ?_
    · rw [Real.norm_of_nonneg (sub_nonneg.2 (hG1 n s))]
      linarith [hG0 n s]
    · filter_upwards [hGlim] with s hs _
      exact tendsto_const_nhds.sub hs
  refine tendsto_nhds_unique hL (hR.congr fun n ↦ ?_)
  exact (lintegral_prod_arrivalTime_of_continuous hr hT hind (hGc n) (hG0 n) t).symm

-- The generating functional of marked Poisson arrivals (`integral_prod_arrivalTime_mark`), as a
-- lower Lebesgue integral.
theorem lintegral_prod_arrivalTime_mark {E : Type*} [MeasurableSpace E] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {T : ℕ → Ω → ℝ} {F : ℕ → Ω → E} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) ρ P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P)
    {g : ℝ → E → ℝ} (hg : Measurable (Function.uncurry g)) (hg0 : ∀ s x, 0 ≤ g s x)
    (hg1 : ∀ s x, g s x ≤ 1) (t : ℝ≥0) :
    ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
        ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - ∫ x, g s x ∂ρ)))) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hTm : AEMeasurable (fun ω i ↦ T i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hT i).aemeasurable
  have hFm : AEMeasurable (fun ω i ↦ F i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hF i).aemeasurable
  have hFlaw : P.map (fun ω i ↦ F i ω) = Measure.infinitePi fun _ : ℕ ↦ ρ :=
    (hFind.hasLaw_infinitePi hF hFm).map_eq
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i with hX
  have hXm : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  -- The functional on the canonical space of interarrival times and marks.
  set Φ : (ℕ → ℝ) × (ℕ → E) → ℝ≥0∞ := fun p ↦ ∏ j ∈ Finset.range (count X t p.1),
    ENNReal.ofReal (g (arrivalTime X (j + 1) p.1) (p.2 j)) with hΦ
  have hΦm : Measurable Φ := by
    have h : Measurable fun (p : (ℕ → ℝ) × (ℕ → E)) (j : ℕ) ↦
        ENNReal.ofReal (g (arrivalTime X (j + 1) p.1) (p.2 j)) :=
      measurable_pi_iff.2 fun j ↦
        (hg.comp (((measurable_arrivalTime hXm (j + 1)).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal
    exact measurable_prod_range.comp (((measurable_count hXm t).comp measurable_fst).prodMk h)
  have hgbar : Measurable fun s ↦ ∫ x, g s x ∂ρ :=
    (hg.stronglyMeasurable.integral_prod_right).measurable
  have hgi : ∀ s, Integrable (g s) ρ := fun s ↦
    Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg0 s x)]; exact hg1 s x)
  have hinner : ∀ x : ℕ → ℝ, ∫⁻ y, Φ (x, y) ∂(Measure.infinitePi fun _ : ℕ ↦ ρ) =
      ∏ j ∈ Finset.range (count X t x),
        ENNReal.ofReal (∫ z, g (arrivalTime X (j + 1) x) z ∂ρ) := by
    intro x
    have hm : ∀ j : ℕ, Measurable fun z : E ↦ ENNReal.ofReal (g (arrivalTime X (j + 1) x) z) :=
      fun j ↦ ENNReal.measurable_ofReal.comp (hg.comp measurable_prodMk_left)
    have hi : iIndepFun (fun (j : ℕ) (y : ℕ → E) ↦
        ENNReal.ofReal (g (arrivalTime X (j + 1) x) (y j)))
        (Measure.infinitePi fun _ : ℕ ↦ ρ) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ)
        (X := fun j z ↦ ENNReal.ofReal (g (arrivalTime X (j + 1) x) z)) hm
    simp only [hΦ]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
      fun j ↦ (hm j).comp (measurable_pi_apply j)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hgi _) (ae_of_all _ (hg0 _)),
      ← lintegral_map (hm j) (measurable_pi_apply j),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) j]
  have hmain : ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
        ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω)) ∂P =
      ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
        ENNReal.ofReal (∫ z, g (arrivalTime T (j + 1) ω) z ∂ρ) ∂P := by
    calc ∫⁻ ω, ∏ j ∈ Finset.range (count T t ω),
          ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω)) ∂P
        = ∫⁻ p, Φ p ∂(P.map fun ω ↦ ((fun i ↦ T i ω), fun i ↦ F i ω)) := by
          rw [lintegral_map' hΦm.aemeasurable (hTm.prodMk hFm)]
          rfl
      _ = ∫⁻ x, ∫⁻ y, Φ (x, y) ∂(Measure.infinitePi fun _ : ℕ ↦ ρ) ∂(P.map fun ω i ↦ T i ω) := by
          rw [hTF.map_prod_eq_prod_map_map hTm hFm, hFlaw, lintegral_prod _ hΦm.aemeasurable]
      _ = ∫⁻ x, ∏ j ∈ Finset.range (count X t x),
            ENNReal.ofReal (∫ z, g (arrivalTime X (j + 1) x) z ∂ρ) ∂(P.map fun ω i ↦ T i ω) := by
          simp_rw [hinner]
      _ = _ := by
          rw [lintegral_map' (Measurable.aemeasurable ?_) hTm]
          · rfl
          · have h : Measurable fun (x : ℕ → ℝ) (j : ℕ) ↦
                ENNReal.ofReal (∫ z, g (arrivalTime X (j + 1) x) z ∂ρ) :=
              measurable_pi_iff.2 fun j ↦
                (hgbar.comp (measurable_arrivalTime hXm (j + 1))).ennreal_ofReal
            exact measurable_prod_range.comp ((measurable_count hXm t).prodMk h)
  rw [hmain, lintegral_prod_arrivalTime hr hT hind hgbar
    (fun s ↦ integral_nonneg (hg0 s)) (fun s ↦ ?_) t]
  calc ∫ x, g s x ∂ρ ≤ ∫ _, (1 : ℝ) ∂ρ := integral_mono (hgi s) (integrable_const _) (hg1 s)
    _ = 1 := by simp

/-- **The generating functional of marked Poisson arrivals.** Let $T_0, T_1, \dots$ be independent
exponential random variables of rate $r > 0$, the interarrival times of a Poisson process with
arrival times $S_j = T_0 + \dots + T_{j-1}$, $j \ge 1$, and let $N_t$ be the number of arrivals in
$[0, t]$. Let $F_0, F_1, \dots$ be independent marks with values in a measurable space $E$, all of
law $\rho$, and suppose that the sequence of marks is independent of the sequence of interarrival
times. Then for every $t \ge 0$ and every measurable $g : \mathbb{R} \times E \to [0, 1]$,
$$\mathbb{E}\Big[\prod_{j=1}^{N_t} g(S_j, F_{j-1})\Big] =
\exp\Big(-r \int_0^t \Big(1 - \int_E g(s, x)\, \rho(dx)\Big)\, ds\Big).$$ -/
theorem integral_prod_arrivalTime_mark {E : Type*} [MeasurableSpace E] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {T : ℕ → Ω → ℝ} {F : ℕ → Ω → E} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) ρ P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P)
    {g : ℝ → E → ℝ} (hg : Measurable (Function.uncurry g)) (hg0 : ∀ s x, 0 ≤ g s x)
    (hg1 : ∀ s x, g s x ≤ 1) (t : ℝ≥0) :
    ∫ ω, ∏ j ∈ Finset.range (count T t ω), g (arrivalTime T (j + 1) ω) (F j ω) ∂P =
      Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - ∫ x, g s x ∂ρ))) := by
  have h := lintegral_prod_arrivalTime_mark hr hT hind hF hFind hTF hg hg0 hg1 t
  have hm' : AEMeasurable (fun ω (j : ℕ) ↦
      ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω))) P :=
    aemeasurable_pi_iff.2 fun j ↦
      (hg.comp_aemeasurable ((aemeasurable_arrivalTime (fun i ↦ (hT i).aemeasurable)
        (j + 1)).prodMk (hF j).aemeasurable)).ennreal_ofReal
  have hm : AEMeasurable (fun ω ↦ ∏ j ∈ Finset.range (count T t ω),
      ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω))) P :=
    measurable_prod_range.comp_aemeasurable
      ((hasLaw_count hr hT hind t).aemeasurable.prodMk hm')
  have he : ∀ ω, ∏ j ∈ Finset.range (count T t ω), g (arrivalTime T (j + 1) ω) (F j ω) =
      (∏ j ∈ Finset.range (count T t ω),
        ENNReal.ofReal (g (arrivalTime T (j + 1) ω) (F j ω))).toReal := fun ω ↦ by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (ENNReal.toReal_ofReal (hg0 _ _)).symm
  simp_rw [he]
  rw [integral_toReal hm (ae_of_all _ fun ω ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top),
    h, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end ProbabilityTheory.PoissonProcess
