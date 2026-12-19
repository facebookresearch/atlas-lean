/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutants

import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.DoobLpInequality
import MathlibExt.Probability.Renewal.ElementaryRate

/-!
# Almost sure limits in the approximate model

This file proves `ae_tendsto_approxCount` (Nicholson, Cheek and Antal, Proposition 2): in the
approximate sequential-mutation model, almost surely `0 < V*_n` and
`Z*_n(t) / (t^{r_n - 1} e^{δ_n t}) → V*_n`.

## Proof outline

The proof is by induction on `n`. For `n = 1` the population is `V*_1 e^{λ_1 t}` with an
exponential `V*_1`. For the step, the type-`(n + 1)` population is seeded by the deterministic
source `ν_n v t^{r_n - 1} e^{δ_n t}` evaluated at `v = V*_n`. For each regime a jointly
measurable `N v y` is built with an almost sure event, not depending on `v`, on which
`0 < N v y` and the normalized seeded population converges to `N v y` for every `v > 0`:

* `λ_{n+1} < δ_n` and `λ_{n+1} = δ_n`: the limit is deterministic (Lemma 1 of the source,
  proved here along the jump chains of the clones with strong laws of large numbers);
* `δ_n < λ_{n+1}`: the limit is `∑_k e^{-λ T_k} W_k`, where `W_k` are the martingale limits of
  independent clones. The seed times for every `v` are read off from the rate-`1` source, which
  gives joint measurability and an event that works for all `v` at once.

Since the event does not depend on `v`, it can be used at `v = V*_n`.

## References

* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1 and
  Proposition 2. <https://doi.org/10.1371/journal.pcbi.1011289>
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants

open scoped NNReal ENNReal

section Helpers

open Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

private lemma source_extension_cadlag {f : ℝ → ℝ}
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    IsCadlag (fun t ↦ f (max t 0)) := by
  constructor
  · rw [isRightContinuous_iff_continuousWithinAt_Ici]
    intro t
    by_cases ht : 0 ≤ t
    · apply (hfr t ht).congr (fun s hs ↦ by simp [ht.trans hs])
      simp [ht]
    · apply (continuousWithinAt_const (b := f 0)).congr_of_eventuallyEq
      · have hneg : t < 0 := lt_of_not_ge ht
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hneg)]
          with s hs
        simp [hs.le]
      · simp [(le_of_not_ge ht)]
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨l, hl⟩ := hfl t ht
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht)] with s hs
      simp [hs.le]
    · refine ⟨f 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
      simp [hs.le.trans (le_of_not_gt ht)]

private lemma source_intervalIntegrable {f : ℝ → ℝ}
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg : IsCadlag g := source_extension_cadlag hfr hfl
  have hbounded := isBounded_image_of_isCadlag_of_isCompact hg isCompact_Icc
    (f := g) (s := Icc a b)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
  have hgInt : IntegrableOn g (Icc a b) :=
    volume.integrableOn_of_bounded (measure_Icc_lt_top.ne)
      hg.isRightContinuous.measurable.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Icc |>.mono fun s hs ↦ hC _ ⟨s, hs, rfl⟩)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  exact hgInt.congr_fun (fun s hs ↦ by simp [g, ha.trans hs.1]) measurableSet_Icc

private lemma tendsto_integral_div_of_derivative {g W q : ℝ → ℝ} {L : ℝ}
    (hg : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b)
    (hq : ContinuousOn q (Ioi 0)) (hW0 : ∀ t > 0, 0 ≤ W t)
    (hW : ∀ t > 0, HasDerivAt W (q t) t) (hWlim : Tendsto W atTop atTop)
    (hlim : Tendsto (fun t ↦ g t / q t) atTop (𝓝 L))
    (hqpos : ∀ᶠ t in atTop, 0 < q t) :
    Tendsto (fun t ↦ (∫ s in 0..t, g s) / W t) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((hlim (ε / 2) (half_pos hε)).and (hqpos.and (eventually_ge_atTop (1 : ℝ))))
  have hA0 : 0 < A := zero_lt_one.trans_le (hA A le_rfl).2.2
  let C : ℝ := (∫ s in 0..A, g s) - L * W A
  have hsmall : ∀ᶠ t in atTop, |C| / W t < ε / 2 := by
    exact (hWlim.const_div_atTop |C|).eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop A, hWlim.eventually_gt_atTop 0, hsmall] with t ht htW htC
  have hsub : Icc A t ⊆ Ioi 0 := fun _ hs ↦ hA0.trans_le hs.1
  have hiq : IntervalIntegrable q volume A t :=
    (hq.mono hsub).intervalIntegrable_of_Icc ht
  have hig := hg A t hA0.le ht
  have hfund : ∫ s in A..t, q s = W t - W A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hW s (hA0.trans_le (uIcc_of_le ht ▸ hs).1)) hiq
  have hmono : ∀ s ∈ Icc A t, |g s - L * q s| ≤ ε / 2 * q s := by
    intro s hs
    obtain ⟨hclose, hpos, _⟩ := hA s hs.1
    rw [Real.dist_eq, div_sub' hpos.ne', mul_comm (q s) L, abs_div, abs_of_pos hpos,
      div_lt_iff₀ hpos] at hclose
    exact hclose.le
  have herror : |∫ s in A..t, (g s - L * q s)| ≤ ε / 2 * (W t - W A) := by
    calc
      _ ≤ ∫ s in A..t, |g s - L * q s| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in A..t, ε / 2 * q s :=
        intervalIntegral.integral_mono_on ht (hig.sub (hiq.const_mul L)).abs
          (hiq.const_mul _) hmono
      _ = _ := by rw [intervalIntegral.integral_const_mul, hfund]
  have hsplit : (∫ s in 0..t, g s) - L * W t =
      C + ∫ s in A..t, (g s - L * q s) := by
    rw [intervalIntegral.integral_sub hig (hiq.const_mul _),
      intervalIntegral.integral_const_mul, hfund,
      ← intervalIntegral.integral_add_adjacent_intervals (hg 0 A le_rfl hA0.le) hig]
    dsimp [C]
    ring
  have hWA : W t - W A ≤ W t := sub_le_self _ (hW0 A hA0)
  rw [Real.dist_eq, div_sub' htW.ne', abs_div, abs_of_pos htW, mul_comm (W t) L, hsplit]
  calc
    _ ≤ (|C| + ε / 2 * (W t - W A)) / W t :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add_right herror _)) htW.le
    _ < ε := by
      rw [add_div]
      have hbound : ε / 2 * (W t - W A) / W t ≤ ε / 2 := by
        rw [div_le_iff₀ htW]
        exact mul_le_mul_of_nonneg_left hWA (half_pos hε).le
      linarith

private lemma tendsto_source_subcritical {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r l : ℝ} (hr : 0 ≤ r) (hl : l < δ)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) :
    Tendsto (fun t ↦ (∫ s in 0..t, exp (-(l * s)) * f s) / (t ^ r * exp ((δ - l) * t)))
      atTop (𝓝 (x / (δ - l))) := by
  let c := δ - l
  have hc : 0 < c := sub_pos.mpr hl
  let W : ℝ → ℝ := fun t ↦ t ^ r * exp (c * t)
  let q : ℝ → ℝ := fun t ↦ W t * (c + r / t)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt W (q t) t := by
    have h := (hasDerivAt_rpow_const (x := t) (p := r) (Or.inl ht.ne')).mul
      (((hasDerivAt_id t).const_mul c).exp)
    have heq : q t = r * t ^ (r - 1) * exp (c * t) +
        t ^ r * (exp (c * t) * (c * 1)) := by
      dsimp [q, W]
      rw [rpow_sub ht, rpow_one]
      ring
    rw [heq]
    exact h
  have hW : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_rpow ht hr)
  have hratio : Tendsto (fun t : ℝ ↦ c + r / t) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_id.const_div_atTop r)
  have hq : ContinuousOn q (Ioi 0) := by
    dsimp [q, W]
    fun_prop (disch := exact fun t ht ↦ (mem_Ioi.mp ht).ne')
  have haux := hlim.div hratio hc.ne'
  apply tendsto_integral_div_of_derivative (q := q) (W := W)
  · intro a b ha hab
    exact (hf a b ha hab).continuousOn_mul (by fun_prop)
  · exact hq
  · intro t ht
    dsimp [W]
    positivity
  · exact hd
  · exact hW
  · apply haux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hexp : exp ((δ - l) * t) = exp (δ * t) * exp (-(l * t)) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [q, W, c, hexp]
    dsimp
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [q, W]
    positivity

private lemma tendsto_source_critical {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) :
    Tendsto (fun t ↦ (∫ s in 0..t, exp (-(δ * s)) * f s) / t ^ (r + 1))
      atTop (𝓝 (x / (r + 1))) := by
  have hr1 : 0 < r + 1 := by linarith
  let q : ℝ → ℝ := fun t ↦ (r + 1) * t ^ r
  apply tendsto_integral_div_of_derivative (q := q)
  · intro a b ha hab
    exact (hf a b ha hab).continuousOn_mul (by fun_prop)
  · dsimp [q]
    fun_prop (disch := positivity)
  · intro t ht
    positivity
  · intro t ht
    simpa [q] using (hasDerivAt_rpow_const (x := t) (p := r + 1) (Or.inl ht.ne'))
  · exact tendsto_rpow_atTop hr1
  · apply (hlim.div tendsto_const_nhds hr1.ne').congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [q, exp_neg]
    dsimp
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [q]
    positivity

private lemma tendsto_cumulative {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) :
    Tendsto (fun t ↦ (∫ s in 0..t, f s) / (t ^ r * exp (δ * t))) atTop (𝓝 (x / δ)) := by
  simpa using tendsto_source_subcritical hf hr hδ hlim

private lemma tendsto_cumulative_atTop {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) :
    Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop := by
  have hnorm : Tendsto (fun t : ℝ ↦ t ^ r * exp (δ * t)) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_rpow ht hr)
  refine (hnorm.atTop_mul_pos (div_pos hx hδ) (tendsto_cumulative hf hδ hr hlim)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_div_cancel₀ _ (by positivity)

private lemma continuousOn_cumulative {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b) :
    ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have ht1 : 0 ≤ t + 1 := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).1 (hf 0 _ le_rfl ht1)
  have hft := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t + 1)
    (by simpa only [uIcc_of_le ht1] using hi)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at hft
  exact (hft t ⟨ht0, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin hmem

private lemma seedTime_le_iff {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hlim : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    (e : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    seedTime f e k ≤ t ↔
      PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) ↦ e' j) (k + 1) e ≤ ∫ s in 0..t, f s := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in 0..t, f s
  let S := PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) ↦ e' j) (k + 1) e
  let E : Set ℝ := Set.Ici 0 ∩ A ⁻¹' Ici S
  change sInf E ≤ t ↔ S ≤ A t
  have hclosed : IsClosed E :=
    (continuousOn_cumulative hf).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  obtain ⟨u, hu0, hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_ge_atTop S)).exists
  have hne : E.Nonempty := ⟨u, hu0, hu⟩
  have hbdd : BddBelow E := ⟨0, fun _ hy ↦ hy.1⟩
  constructor
  · intro h
    have hv := hclosed.csInf_mem hne hbdd
    have hmono : A (sInf E) ≤ A t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf 0 (sInf E) le_rfl hv.1) (hf (sInf E) t hv.1 h)
      have hnon := intervalIntegral.integral_nonneg (μ := volume) h
        (fun s hs ↦ hf0 s (hv.1.trans hs.1))
      linarith
    exact hv.2.trans hmono
  · intro h
    exact csInf_le hbdd ⟨ht, h⟩

private lemma integrableOn_weighted_source {f : ℝ → ℝ}
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    {x δ r l : ℝ} (hr : 0 ≤ r) (hl : δ < l)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) :
    IntegrableOn (fun t ↦ exp (-(l * t)) * f t) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ exp (-(l * t)) * f (max t 0)
  have hmeas : Measurable g := by
    apply Measurable.mul (by fun_prop)
    exact (source_extension_cadlag hfr hfl).isRightContinuous.measurable
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hlim.eventually (eventually_lt_nhds (lt_add_one x))).and
      (eventually_ge_atTop (1 : ℝ)))
  have hT0 : 0 ≤ T := zero_le_one.trans (hT T le_rfl).2
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ r * exp (-((l - δ) * t))) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_Ioi (a := r + 1)
      (by linarith : 0 < r + 1) (sub_pos.mpr hl)
  have hle : IntegrableOn g (Ioi T) := by
    apply ((hi.mono_set (Ioi_subset_Ioi hT0)).const_mul (x + 1)).mono'
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hT0.trans_lt ht
    have hbound := (hT t ht.le).1.le
    rw [div_le_iff₀ (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _))] at hbound
    have hexp : exp (-((l - δ) * t)) = exp (-(l * t)) * exp (δ * t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [Real.norm_eq_abs, show g t = exp (-(l * t)) * f t by simp [g, ht0.le],
      abs_of_nonneg (mul_nonneg (exp_pos _).le (hf0 _ ht0.le)), hexp]
    calc
      _ ≤ exp (-(l * t)) * ((x + 1) * (t ^ r * exp (δ * t))) :=
        mul_le_mul_of_nonneg_left hbound (exp_pos _).le
      _ = _ := by ring
  have hiT : IntegrableOn g (Ioc 0 T) := by
    have hInt := (source_intervalIntegrable hfr hfl le_rfl hT0).continuousOn_mul
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ exp (-(l * t))) (uIcc 0 T))
    exact hInt.1.congr_fun (fun s hs ↦ by simp [g, hs.1.le]) measurableSet_Ioc
  have hcover : Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := Ioc_union_Ioi_eq_Ioi hT0
  have hgInt : IntegrableOn g (Ioi 0) := hcover ▸ hiT.union hle
  exact hgInt.congr_fun (fun t ht ↦ by simp [g, ht.le]) measurableSet_Ioi

private lemma tendsto_seededClones_of_summable_bounds {f : ℝ → ℝ} {b d : ℝ≥0} {ω : SeedInput}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    (l : ℝ) (W B : ℕ → ℝ)
    (hW : ∀ k, Tendsto
      (fun s ↦ (cellCount (cloneRates b d) 1 1 (ω.2 k) s : ℝ) / exp (l * s))
      atTop (𝓝 (W k)))
    (hB : ∀ k s, 0 ≤ s →
      (cellCount (cloneRates b d) 1 1 (ω.2 k) s : ℝ) / exp (l * s) ≤ B k)
    (hsum : Summable (fun k ↦ exp (-(l * seedTime f ω.1 k)) * B k)) :
    Tendsto (fun t ↦ seededClones f b d ω t / exp (l * t)) atTop
      (𝓝 (∑' k, exp (-(l * seedTime f ω.1 k)) * W k)) := by
  let T := seedTime f ω.1
  let F : ℝ → ℕ → ℝ := fun t k ↦
    if T k ≤ t then (cellCount (cloneRates b d) 1 1 (ω.2 k) (t - T k) : ℝ) / exp (l * t) else 0
  have hfactor (k : ℕ) (t : ℝ) :
      exp (l * t) = exp (l * T k) * exp (l * (t - T k)) := by
    rw [← exp_add]
    congr 1
    ring
  have hterm (k : ℕ) (t : ℝ) (ht : T k ≤ t) : F t k =
      exp (-(l * T k)) *
        ((cellCount (cloneRates b d) 1 1 (ω.2 k) (t - T k) : ℝ) / exp (l * (t - T k))) := by
    simp only [F, ite_eq_left ht]
    rw [hfactor k t, exp_neg]
    ring
  have hp (k : ℕ) : Tendsto (fun t ↦ F t k) atTop (𝓝 (exp (-(l * T k)) * W k)) := by
    have ha : Tendsto (fun t : ℝ ↦ t - T k) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    apply ((hW k).comp ha |>.const_mul (exp (-(l * T k)))).congr'
    filter_upwards [eventually_ge_atTop (T k)] with t ht
    exact (hterm k t ht).symm
  have hb (t : ℝ) (k : ℕ) : ‖F t k‖ ≤ exp (-(l * T k)) * B k := by
    by_cases hk : T k ≤ t
    · rw [hterm k t hk, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB k _ (sub_nonneg.mpr hk)) (exp_pos _).le
    · simp only [F, ite_eq_right hk, norm_zero]
      exact mul_nonneg (exp_pos _).le ((by positivity : 0 ≤
        (cellCount (cloneRates b d) 1 1 (ω.2 k) 0 : ℝ) / exp (l * 0)).trans (hB k 0 le_rfl))
  refine (tendsto_tsum_of_dominated_convergence hsum hp (Eventually.of_forall hb)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold seededClones
  rw [← tsum_div_const]
  congr 1
  funext k
  have hk := seedTime_le_iff hf hf0 hdiv ω.1 k ht
  simp only [F, T, hk]
  split_ifs
  · rfl
  · simp

private noncomputable abbrev gaps : Measure (ℕ → ℝ) :=
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

private abbrev gap (i : ℕ) (e : ℕ → ℝ) : ℝ := e i

private lemma hasLaw_gap (i : ℕ) : HasLaw (gap i) (expMeasure ((1 : ℝ≥0) : ℝ)) gaps := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  simpa using Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) i

private lemma iIndepFun_gap : iIndepFun gap gaps := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

private lemma ae_seed_count :
    ∀ᵐ e ∂gaps,
      Tendsto (fun n ↦ PoissonProcess.arrivalTime (fun i (v : ℕ → ℝ) ↦ v i) n e)
        atTop atTop ∧
      Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count (fun i (v : ℕ → ℝ) ↦ v i) u e : ℝ) / u)
        atTop (𝓝 1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hpos := PoissonProcess.ae_interarrival_pos (r := 1) one_pos hasLaw_gap
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i e ↦ max (gap i e) 0
  have hXT (i : ℕ) : gap i =ᵐ[gaps] X i := by
    filter_upwards [hpos] with e he
    exact (max_eq_left (he i).le).symm
  have hX (i : ℕ) : HasLaw (X i) (expMeasure ((1 : ℝ≥0) : ℝ)) gaps :=
    (hasLaw_gap i).congr (hXT i).symm
  have hXmeas (i : ℕ) : Measurable (X i) := (measurable_pi_apply i).max measurable_const
  let p : RenewalProcess gaps :=
    { gap := X
      measurable_gap := hXmeas
      gap_nonneg := fun _ _ ↦ le_max_right _ _
      indep_gap := iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
        (X := fun _ x ↦ max x 0) (fun _ ↦ measurable_id.max measurable_const)
      identDistrib_gap := fun i ↦ (hX i).identDistrib (hX 0)
      measure_gap_pos := by
        have h : ∀ᵐ e ∂gaps, 0 < X 0 e := by
          filter_upwards [hpos] with e he
          exact (he 0).trans_le (le_max_left _ _)
        have hfull := (mem_ae_iff_prob_eq_one (μ := gaps)
          (measurableSet_lt measurable_const (hXmeas 0))).1 h
        rw [hfull]
        exact zero_lt_one }
  have hp : p.IsPositiveRecurrent :=
    p.isPositiveRecurrent_iff_integrable.2 ((hX 0).integrable (integrable_id_expMeasure one_pos))
  have hp1 : p.rate = 1 := by
    simpa using (p.rate_eq_and_isPoissonProcess_count (r := 1) one_pos (hX 0)).1
  filter_upwards [hpos, p.ae_tendsto_arrivalTime, hp1 ▸ p.ae_tendsto_count_div hp] with e he hS hN
  have heq (n : ℕ) : PoissonProcess.arrivalTime X n e = PoissonProcess.arrivalTime gap n e := by
    simp only [PoissonProcess.arrivalTime, X, max_eq_left (he _).le]
  refine ⟨hS.congr heq, hN.congr ?_⟩
  intro u
  have hcount : PoissonProcess.count X u e = PoissonProcess.count gap u e := by
    simp only [PoissonProcess.count, heq]
  rw [hcount]

private lemma seedTime_nonneg (f : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    0 ≤ seedTime f e k := by
  unfold seedTime
  by_cases h : {t | 0 ≤ t ∧
      PoissonProcess.arrivalTime gap (k + 1) e ≤ ∫ s in 0..t, f s}.Nonempty
  · exact le_csInf h (fun _ ht ↦ ht.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

private lemma measurable_seedTime {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    (k : ℕ) : Measurable (fun e ↦ seedTime f e k) := by
  apply measurable_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · have hpre : (fun e ↦ seedTime f e k) ⁻¹' Set.Iic t =
        {e | PoissonProcess.arrivalTime gap (k + 1) e ≤ ∫ s in 0..t, f s} :=
      Set.ext fun e ↦ seedTime_le_iff hf hf0 hdiv e k ht
    rw [hpre]
    exact measurableSet_le (Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i))
      measurable_const
  · have hpre : (fun e ↦ seedTime f e k) ⁻¹' Set.Iic t = ∅ := by
      ext e
      simpa using fun h ↦ ht ((seedTime_nonneg f e k).trans h)
    rw [hpre]
    exact MeasurableSet.empty

private lemma seedTime_intensity {f : ℝ → ℝ}
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop) :
    (Measure.sum fun k ↦ gaps.map (fun e ↦ seedTime f e k)) =
      (volume.restrict (Ici 0)).withDensity (fun t ↦ ENNReal.ofReal (f (max t 0))) := by
  classical
  let M := Measure.sum fun k ↦ gaps.map (fun e ↦ seedTime f e k)
  let ν := (volume.restrict (Ici 0)).withDensity (fun t ↦ ENNReal.ofReal (f (max t 0)))
  let A : ℝ → ℝ := fun t ↦ ∫ s in 0..t, f s
  have hf a b ha hab := source_intervalIntegrable hfr hfl (a := a) (b := b) ha hab
  have hT k := measurable_seedTime hf hf0 hdiv k
  have hM (t : ℝ) : M (Set.Iic t) = ENNReal.ofReal (A (max t 0)) := by
    by_cases ht : 0 ≤ t
    · have hAt : 0 ≤ A t := intervalIntegral.integral_nonneg ht (fun s hs ↦ hf0 s hs.1)
      let u := (A t).toNNReal
      have hu : (u : ℝ) = A t := Real.coe_toNNReal _ hAt
      let E (k : ℕ) : Set (ℕ → ℝ) := (fun e ↦ seedTime f e k) ⁻¹' Set.Iic t
      have hE (k : ℕ) : MeasurableSet (E k) := (hT k) measurableSet_Iic
      have hlaw : HasLaw (PoissonProcess.count gap u) (poissonMeasure u) gaps := by
        simpa using PoissonProcess.hasLaw_count (r := 1) one_pos hasLaw_gap iIndepFun_gap u
      have hexpect : ∫⁻ e, (PoissonProcess.count gap u e : ℝ≥0∞) ∂gaps = u := by
        rw [hlaw.lintegral_comp (measurable_of_countable _).aemeasurable]
        simp_rw [← ENNReal.ofReal_natCast]
        have hi := integrable_natCast_poissonMeasure u
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun n ↦ by positivity),
          integral_natCast_poissonMeasure, ENNReal.ofReal_coe_nnreal]
      rw [max_eq_left ht, ← hu, ENNReal.ofReal_coe_nnreal, ← hexpect]
      have hlin (k : ℕ) :
          gaps (E k) = ∫⁻ e, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) e ∂gaps := by
        rw [lintegral_indicator (hE k)]
        simp
      rw [show M (Set.Iic t) = ∑' k, gaps (E k) by
        rw [Measure.sum_apply _ measurableSet_Iic]
        congr 1
        funext k
        exact Measure.map_apply (hT k) measurableSet_Iic]
      simp_rw [hlin]
      rw [← lintegral_tsum (fun k ↦ (measurable_const.indicator (hE k)).aemeasurable)]
      apply lintegral_congr_ae
      filter_upwards [ae_seed_count] with e he
      let F : Set ℕ := {k | PoissonProcess.arrivalTime gap (k + 1) e ≤ u}
      have hF : F.Finite := by
        obtain ⟨n, hn⟩ := eventually_atTop.mp (he.1.eventually_gt_atTop (u : ℝ))
        apply (Set.finite_Iio n).subset
        intro k hk
        by_contra h
        have hkn : n ≤ k + 1 := by
          simp only [Set.mem_Iio, not_lt] at h
          omega
        exact (not_le.mpr (hn _ hkn)) hk
      have hiff (k : ℕ) : e ∈ E k ↔ k ∈ F := by
        change seedTime f e k ≤ t ↔ PoissonProcess.arrivalTime gap (k + 1) e ≤ (u : ℝ)
        rw [hu, seedTime_le_iff hf hf0 hdiv e k ht]
      simp only [Set.indicator_apply, hiff, PoissonProcess.count]
      change (∑' k, if k ∈ F then (1 : ℝ≥0∞) else 0) = (F.ncard : ℝ≥0∞)
      rw [tsum_eq_sum (s := hF.toFinset), Set.ncard_eq_toFinset_card _ hF]
      · calc
          _ = ∑ _ ∈ hF.toFinset, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl (fun i hi ↦ ite_eq_left (hF.mem_toFinset.1 hi))
          _ = _ := by simp
      · intro k hk
        exact ite_eq_right (fun h ↦ hk (hF.mem_toFinset.2 h))
    · rw [max_eq_right (le_of_not_ge ht), Measure.sum_apply _ measurableSet_Iic]
      have hz (k : ℕ) : gaps.map (fun e ↦ seedTime f e k) (Set.Iic t) = 0 := by
        rw [Measure.map_apply (hT k) measurableSet_Iic]
        have heq : (fun e ↦ seedTime f e k) ⁻¹' Set.Iic t = ∅ := by
          ext e
          simpa using fun h ↦ ht ((seedTime_nonneg f e k).trans h)
        rw [heq, measure_empty]
      simp only [hz, tsum_zero, A, intervalIntegral.integral_same, ENNReal.ofReal_zero]
  have hν (t : ℝ) : ν (Set.Iic t) = ENNReal.ofReal (A (max t 0)) := by
    have hset : Set.Iic t ∩ Set.Ici (0 : ℝ) = Icc 0 t := by
      ext s
      simp [and_comm]
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset]
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      have hi : IntegrableOn f (Icc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hf 0 t le_rfl ht)
      have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ f s :=
        (ae_restrict_mem measurableSet_Icc).mono (fun s hs ↦ hf0 s hs.1)
      rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono
        (fun s hs ↦ show ENNReal.ofReal (f (max s 0)) = ENNReal.ofReal (f s) by simp [hs.1])),
        ← ofReal_integral_eq_lintegral_ofReal hi ha, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht]
    · rw [Set.Icc_eq_empty ht, Measure.restrict_empty, lintegral_zero_measure,
        max_eq_right (le_of_not_ge ht)]
      simp [A]
  change M = ν
  refine Measure.ext_of_Ioc' M ν (fun a b _ ↦ ?_) (fun a b hab ↦ ?_)
  · have hfin : M (Set.Iic b) ≠ ⊤ := by rw [hM]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (measure_mono fun _ hs ↦ hs.2)
  · have hsdiff : Set.Iic b \ Set.Iic a = Ioc a b := by
      ext t
      simp [and_comm]
    rw [← hsdiff, measure_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
      (hM a ▸ ENNReal.ofReal_ne_top), measure_sdiff (Set.Iic_subset_Iic.mpr hab.le)
      measurableSet_Iic.nullMeasurableSet (hν a ▸ ENNReal.ofReal_ne_top),
      hM a, hM b, hν a, hν b]

private lemma lintegral_tsum_seed_marks {f : ℝ → ℝ} {b d : ℝ≥0}
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {ψ : Steps 1 → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ ω, ∑' k, φ (seedTime f ω.1 k) * ψ (ω.2 k) ∂seedInputMeasure b d) =
      (∫⁻ t in Ici 0, ENNReal.ofReal (f (max t 0)) * φ t) *
        ∫⁻ y, ψ y ∂exactMeasure (cloneRates b d) 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hf a b ha hab := source_intervalIntegrable hfr hfl (a := a) (b := b) ha hab
  have hT k := measurable_seedTime hf hf0 hdiv k
  let μ := exactMeasure (cloneRates b d) 1
  have hterm (k : ℕ) :
      (∫⁻ ω, φ (seedTime f ω.1 k) * ψ (ω.2 k) ∂seedInputMeasure b d) =
        (∫⁻ t, φ t ∂(gaps.map (fun e ↦ seedTime f e k))) * ∫⁻ y, ψ y ∂μ := by
    rw [lintegral_map hφ (hT k), seedInputMeasure,
      lintegral_prod_mul (f := fun e ↦ φ (seedTime f e k)) (g := fun Y : ℕ → Steps 1 ↦ ψ (Y k))
        (hφ.comp (hT k)).aemeasurable (hψ.comp (measurable_pi_apply k)).aemeasurable]
    congr 1
    rw [← lintegral_map hψ (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hm (k : ℕ) : Measurable (fun ω : SeedInput ↦
      φ (seedTime f ω.1 k) * ψ (ω.2 k)) :=
    (hφ.comp ((hT k).comp measurable_fst)).mul
      (hψ.comp ((measurable_pi_apply k).comp measurable_snd))
  rw [lintegral_tsum (fun k ↦ (hm k).aemeasurable)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← lintegral_sum_measure, seedTime_intensity hf0 hfr hfl hdiv,
    lintegral_withDensity_eq_lintegral_mul _
      (source_extension_cadlag hfr hfl).isRightContinuous.measurable.ennreal_ofReal hφ]
  rfl

private lemma ae_clone_sequence {b d : ℝ≥0} {p : Steps 1 → Prop}
    (hp : ∀ᵐ y ∂exactMeasure (cloneRates b d) 1, p y) :
    ∀ᵐ ω ∂seedInputMeasure b d, ∀ k, p (ω.2 k) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let μ := exactMeasure (cloneRates b d) 1
  have hmap : (seedInputMeasure b d).map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
    rw [seedInputMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  refine ae_of_ae_map (p := fun Y : ℕ → Steps 1 ↦ ∀ k, p (Y k))
    measurable_snd.aemeasurable ?_
  rw [hmap, ae_all_iff]
  intro k
  refine ae_of_ae_map (f := fun Y : ℕ → Steps 1 ↦ Y k)
    (measurable_pi_apply k).aemeasurable ?_
  rw [Measure.infinitePi_map_eval]
  exact hp

private lemma ae_exists_positive_clone {b d : ℝ≥0} {W : Steps 1 → ℝ}
    (hm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hi : Integrable W (exactMeasure (cloneRates b d) 1))
    (hmean : ∫ y, W y ∂exactMeasure (cloneRates b d) 1 = 1) :
    ∀ᵐ ω ∂seedInputMeasure b d, ∃ k, 0 < W (ω.2 k) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let μ := exactMeasure (cloneRates b d) 1
  let ν := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X (k : ℕ) (α : ℕ → Steps 1) : ℝ := W (α k)
  have hX (k : ℕ) : HasLaw (X k) (μ.map W) ν := by
    refine ⟨(hm.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
    rw [show X k = W ∘ fun α ↦ α k from rfl, ← Measure.map_map hm (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
  have hEval (k : ℕ) : HasLaw (fun α : ℕ → Steps 1 ↦ α k) μ ν :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  have hind : iIndepFun X ν := iIndepFun_infinitePi (X := fun _ ↦ W) (fun _ ↦ hm)
  have hs := strong_law_ae_real X ((hEval 0).integrable_comp hi)
    (fun _ _ hij ↦ hind.indepFun hij) (fun k ↦ (hX k).identDistrib (hX 0))
  have hmap : (seedInputMeasure b d).map Prod.snd = ν := by
    rw [seedInputMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have hmean' : ∫ α, X 0 α ∂ν = 1 := by
    change (∫ α, (W ∘ fun α ↦ α 0) α ∂ν) = 1
    rw [(hEval 0).integral_comp hm.aestronglyMeasurable, hmean]
  rw [hmean'] at hs
  refine ae_of_ae_map (p := fun α : ℕ → Steps 1 ↦ ∃ k, 0 < W (α k))
    measurable_snd.aemeasurable ?_
  rw [hmap]
  filter_upwards [hs] with α hα
  by_contra! h
  have heq (k : ℕ) : X k α = 0 := (h k).antisymm (hW0 _)
  simp only [heq, Finset.sum_const_zero, zero_div] at hα
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hα)

private abbrev CloneState := Fin 2 → ℕ

private noncomputable abbrev cloneKernel (b d : ℝ≥0) :=
  EventJumpHold.jumpPMF (eventRate (cloneRates b d) 1) (eventSucc 1)
    (eventRate_nonneg (cloneRates b d) 1)

private noncomputable abbrev cloneHold (b d : ℝ≥0) :=
  EventJumpHold.holdRate (eventRate (cloneRates b d) 1)

private lemma cloneHold_pos (b d : ℝ≥0) (z : CloneState) : 0 < cloneHold b d z :=
  EventJumpHold.holdRate_pos _ (eventRate_nonneg _ _) z

private lemma cloneRate_sum (b d : ℝ≥0) (z : CloneState) :
    EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z =
      ((b : ℝ) + d) * ((z 0 : ℝ) + z 1) := by
  unfold EventJumpHold.totalRate
  rw [Fintype.sum_prod_type]
  norm_num [eventRate, cloneRates, Fin.sum_univ_succ]
  ring

private lemma clone_jump_weighted {b d : ℝ≥0} (z : CloneState)
    (h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z ≠ 0)
    (V : CloneState → ℝ≥0) :
    ENNReal.ofReal (cloneHold b d z) * ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure =
      ENNReal.ofReal (∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ)) := by
  classical
  let q := EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z
  have hq : 0 < q := by
    rw [show q = _ from cloneRate_sum b d z]
    exact lt_of_le_of_ne (by positivity) (Ne.symm (cloneRate_sum b d z ▸ h))
  have hs : Measurable (fun e : Fin 3 × Fin 2 ↦ eventSucc 1 e z) := measurable_of_countable _
  rw [show cloneHold b d z = q from EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h]
  unfold cloneKernel EventJumpHold.jumpPMF
  simp only [dite_eq_right h]
  rw [← PMF.toMeasure_map _ _ hs, lintegral_map (measurable_of_countable _) hs,
    lintegral_fintype, Finset.mul_sum]
  have hterm (e : Fin 3 × Fin 2) : ENNReal.ofReal q *
      ((V (eventSucc 1 e z) : ℝ≥0∞) *
        (EventJumpHold.eventPMF (eventRate (cloneRates b d) 1)
          (eventRate_nonneg (cloneRates b d) 1) z h).toMeasure {e}) =
      ENNReal.ofReal (eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ)) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      EventJumpHold.eventPMF, PMF.ofFintype_apply, ← ENNReal.ofReal_coe_nnreal]
    have hV : 0 ≤ (V (eventSucc 1 e z) : ℝ) := NNReal.coe_nonneg _
    rw [← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_mul hq.le]
    congr 1
    change q * ((V (eventSucc 1 e z) : ℝ) *
      (eventRate (cloneRates b d) 1 e z / q)) = _
    field_simp
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, ← ENNReal.ofReal_sum_of_nonneg
    (f := fun e ↦ eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ))
    fun e _ ↦ mul_nonneg (eventRate_nonneg _ _ _ _) (V _).2]

private lemma clone_drift_of_generator {b d : ℝ≥0} {c : ℝ} (hc : 0 ≤ c)
    (V : CloneState → ℝ≥0) (z : CloneState)
    (hV : ∑ e, eventRate (cloneRates b d) 1 e z *
        ((V (eventSucc 1 e z) : ℝ) - V z) ≤ c * V z) :
    ENNReal.ofReal (cloneHold b d z) * ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure ≤
      ENNReal.ofReal (cloneHold b d z + c) * V z := by
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · have hP : cloneKernel b d z = PMF.pure z :=
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h
    rw [hP, PMF.toMeasure_pure, lintegral_dirac]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hc)) _
  · rw [clone_jump_weighted z h, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul]
    · apply ENNReal.ofReal_le_ofReal
      simp_rw [mul_sub] at hV
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hV
      have hq := EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero
        (eventRate (cloneRates b d) 1) z h
      change cloneHold b d z = ∑ e, eventRate (cloneRates b d) 1 e z at hq
      rw [← hq] at hV
      linarith
    · exact add_nonneg (cloneHold_pos b d z).le hc

private def cloneSize (z : CloneState) : ℝ≥0 := (z 0 : ℝ≥0) + z 1

private def cloneSizePolynomial (a j : ℝ≥0) (z : CloneState) : ℝ≥0 :=
  a * cloneSize z ^ 2 + j * cloneSize z

private lemma clone_generator_size_polynomial (a j b d : ℝ≥0) (z : CloneState) :
    ∑ e, eventRate (cloneRates b d) 1 e z *
        ((cloneSizePolynomial a j (eventSucc 1 e z) : ℝ) - cloneSizePolynomial a j z) =
      2 * a * ((b : ℝ) - d) * (cloneSize z : ℝ) ^ 2 +
        (a * ((b : ℝ) + d) + j * ((b : ℝ) - d)) * cloneSize z := by
  rw [Fintype.sum_prod_type]
  cases h0 : z 0 <;> cases h1 : z 1 <;>
    norm_num [Fin.sum_univ_succ, eventRate, eventSucc, cloneRates, cloneSizePolynomial,
      cloneSize, h0, h1, Function.update_apply, Nat.cast_succ] <;> ring

private lemma cloneHold_bdd (b d : ℝ≥0) (m : ℝ≥0) :
    ∃ K : ℝ, ∀ z, cloneSize z < m → cloneHold b d z ≤ K := by
  refine ⟨max 1 (((b : ℝ) + d) * m), fun z hz ↦ ?_⟩
  unfold cloneHold EventJumpHold.holdRate
  split_ifs
  · exact le_max_left _ _
  · rw [cloneRate_sum]
    refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change (cloneSize z : ℝ) ≤ m
    exact_mod_cast hz.le

private lemma clone_size_drift (b d : ℝ≥0) (z : CloneState) :
    ENNReal.ofReal (cloneHold b d z) *
        ∫⁻ y, (cloneSize y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure ≤
      ENNReal.ofReal (cloneHold b d z + max ((b : ℝ) - d) 0) * cloneSize z := by
  apply clone_drift_of_generator (le_max_right _ _)
  simpa [cloneSizePolynomial] using
    (le_of_eq (clone_generator_size_polynomial 0 1 b d z)).trans
      (show _ ≤ max ((b : ℝ) - d) 0 * (cloneSize z : ℝ) from by
        simpa using mul_le_mul_of_nonneg_right (le_max_left ((b : ℝ) - d) 0) (cloneSize z).2)

private lemma clone_size_drift_eq {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) (z : CloneState) :
    ENNReal.ofReal (cloneHold b d z) *
        ∫⁻ y, (cloneSize y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure =
      ENNReal.ofReal (cloneHold b d z + ((b : ℝ) - d)) * cloneSize z := by
  let q := cloneHold b d z
  let l := (b : ℝ) - d
  have hq : 0 < q := cloneHold_pos b d z
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · have hsize : (cloneSize z : ℝ) = 0 := by
      rw [cloneRate_sum] at h
      have hpos : 0 < (b : ℝ) + d := by linarith [NNReal.coe_nonneg d]
      simpa [cloneSize, hpos.ne'] using h
    have hzero : cloneSize z = 0 := NNReal.coe_eq_zero.mp hsize
    rw [show cloneKernel b d z = PMF.pure z from
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h,
      PMF.toMeasure_pure, lintegral_dirac, hzero]
    simp
  · rw [clone_jump_weighted z h, ← ENNReal.ofReal_coe_nnreal (p := cloneSize z),
      ← ENNReal.ofReal_mul (add_nonneg hq.le hl.le)]
    congr 1
    have hd : ∑ e, eventRate (cloneRates b d) 1 e z *
        ((cloneSize (eventSucc 1 e z) : ℝ) - cloneSize z) = l * cloneSize z := by
      simpa [cloneSizePolynomial, l] using clone_generator_size_polynomial 0 1 b d z
    simp_rw [mul_sub] at hd
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      show (∑ e, eventRate (cloneRates b d) 1 e z) = q from
        (EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h).symm] at hd
    linarith

private noncomputable def cloneDiscountStep (b d : ℝ≥0) (z : CloneState)
    (a : (CloneState → CloneState) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(((b : ℝ) - d) * (a.2 / cloneHold b d z)))) * cloneSize (a.1 z)

private lemma cloneDiscountStep_measurable (b d : ℝ≥0) (z : CloneState) :
    Measurable (cloneDiscountStep b d z) :=
  (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
    ((measurable_of_countable (fun y : CloneState ↦ (cloneSize y : ℝ≥0∞))).comp
      ((measurable_pi_apply z).comp measurable_fst))

private lemma clone_lintegral_discount_step {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d)
    (z : CloneState) : ∫⁻ a, cloneDiscountStep b d z a ∂JumpHold.stepMeasure (cloneKernel b d) =
      cloneSize z := by
  let q := cloneHold b d z
  let l := (b : ℝ) - d
  let P := cloneKernel b d
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hq : 0 < q := cloneHold_pos b d z
  have hqc : 0 < q + l := by linarith
  have hV : Measurable (fun y : CloneState ↦ (cloneSize y : ℝ≥0∞)) := measurable_of_countable _
  have hm : Measurable (fun a : CloneState → CloneState ↦ (cloneSize (a z) : ℝ≥0∞)) :=
    hV.comp (measurable_pi_apply z)
  have hmap : ∫⁻ a : CloneState → CloneState,
      (cloneSize (a z) : ℝ≥0∞) ∂Measure.infinitePi (fun y ↦ (P y).toMeasure) =
      ∫⁻ y, (cloneSize y : ℝ≥0∞) ∂(P z).toMeasure := by
    rw [← Measure.infinitePi_map_eval (fun y ↦ (P y).toMeasure) z,
      lintegral_map hV (measurable_pi_apply z)]
  have hcon : ∀ e : ℝ, ∫⁻ a : CloneState → CloneState, cloneDiscountStep b d z (a, e)
      ∂Measure.infinitePi (fun y ↦ (P y).toMeasure) =
        ENNReal.ofReal (exp (-((l / q) * e))) * ∫⁻ y, (cloneSize y : ℝ≥0∞) ∂(P z).toMeasure := by
    intro e
    simp only [cloneDiscountStep]
    rw [lintegral_const_mul _ hm, hmap]
    congr 4
    ring
  rw [JumpHold.stepMeasure, lintegral_prod_symm _ (cloneDiscountStep_measurable b d z).aemeasurable,
    lintegral_congr hcon, lintegral_mul_const _ (by fun_prop),
    JumpHold.lintegral_exp_neg_mul_expMeasure_one (div_nonneg hl.le hq.le)]
  have he : 1 / (1 + l / q) = q / (q + l) := by field_simp
  rw [he, ENNReal.ofReal_div_of_pos hqc, div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal q * ∫⁻ y, (cloneSize y : ℝ≥0∞) ∂(P z).toMeasure) *
        (ENNReal.ofReal (q + l))⁻¹ := by ac_rfl
    _ = _ := by
      rw [clone_size_drift_eq hl z, mul_right_comm,
        ENNReal.mul_inv_cancel (by simpa using hqc) ENNReal.ofReal_ne_top, one_mul]

private lemma ae_clone_nonexplosion (b d : ℝ≥0) :
    ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1,
      Tendsto (JumpHold.jumpTime (cloneHold b d) (initialState 1) ω) atTop atTop :=
  JumpHold.ae_tendsto_jumpTime_atTop (P := cloneKernel b d) (cloneHold_pos b d)
    (le_max_right _ _) (clone_size_drift b d) (cloneHold_bdd b d) (initialState 1)

private lemma clone_lintegral_size_le (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (cellCount (cloneRates b d) 1 1 ω t : ℝ≥0∞) ∂exactMeasure (cloneRates b d) 1 ≤
      ENNReal.ofReal (exp (max ((b : ℝ) - d) 0 * t)) := by
  calc
    _ ≤ ∫⁻ ω, (cloneSize (JumpHold.path (cloneHold b d) (initialState 1) ω t) : ℝ≥0∞)
        ∂JumpHold.inputMeasure (cloneKernel b d) := by
      apply lintegral_mono
      intro ω
      change ((JumpHold.path (cloneHold b d) (initialState 1) ω t 1 : ℕ) : ℝ≥0∞) ≤ _
      simp [cloneSize]
    _ ≤ _ := by
      simpa [cloneSize, initialState] using
        JumpHold.lintegral_path_le (P := cloneKernel b d) (cloneHold_pos b d)
          (le_max_right _ _) (clone_size_drift b d) (cloneHold_bdd b d) (initialState 1) ht

private noncomputable def cloneQuadratic (b d : ℝ≥0) : ℝ≥0 :=
  (((b : ℝ) + d) / ((b : ℝ) - d)).toNNReal

private lemma clone_quadratic_drift {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) (z : CloneState) :
    ENNReal.ofReal (cloneHold b d z) * ∫⁻ y,
        (cloneSizePolynomial 1 (cloneQuadratic b d) y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure ≤
      ENNReal.ofReal (cloneHold b d z + 2 * ((b : ℝ) - d)) *
        cloneSizePolynomial 1 (cloneQuadratic b d) z := by
  apply clone_drift_of_generator (by positivity)
  apply le_of_eq
  rw [clone_generator_size_polynomial]
  have hq : (cloneQuadratic b d : ℝ) = ((b : ℝ) + d) / ((b : ℝ) - d) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hl.le)
  simp only [cloneSizePolynomial, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_one, one_mul, mul_one, hq]
  field_simp
  ring

private lemma clone_lintegral_discounted_square_le {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(2 * ((b : ℝ) - d) *
        JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n))) *
        (cloneSize (ctmcJumpChain (initialState 1) ω n) : ℝ≥0∞) ^ 2
        ∂exactMeasure (cloneRates b d) 1 ≤ 1 + cloneQuadratic b d := by
  have h := JumpHold.lintegral_exp_jumpTime_mul_le (P := cloneKernel b d) (cloneHold_pos b d)
    (show 0 ≤ 2 * ((b : ℝ) - d) by positivity) (clone_quadratic_drift hl) n (initialState 1)
  refine (lintegral_mono fun ω ↦ ?_).trans (h.trans_eq ?_)
  · apply mul_le_mul_right
    simp [cloneSizePolynomial]
  · simp [cloneSizePolynomial, cloneSize, initialState]

private def cloneFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Steps 1)) where
  seq n := ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (fun ω : Steps 1 ↦ ω k) inferInstance
  mono' _ n h := iSup₂_le fun k hk ↦ le_iSup₂ (f := fun k (_ : k ∈ Set.Iio n) ↦
    MeasurableSpace.comap (fun ω : Steps 1 ↦ ω k) inferInstance) k (lt_of_lt_of_le hk h)
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private lemma measurable_clone_past_step {j n : ℕ} (hj : j < n) :
    Measurable[cloneFiltration n] (fun ω : Steps 1 ↦ ω j) := by
  apply (comap_measurable (fun ω : Steps 1 ↦ ω j)).mono _ le_rfl
  exact le_iSup₂ (f := fun k (_ : k ∈ Set.Iio n) ↦
    MeasurableSpace.comap (fun ω : Steps 1 ↦ ω k) inferInstance) j hj

private lemma measurable_clone_past_state (n : ℕ) :
    Measurable[cloneFiltration n] (fun ω : Steps 1 ↦ ctmcJumpChain (initialState 1) ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have he : Measurable (fun p : CloneState × (CloneState → CloneState) ↦ p.2 p.1) :=
      measurable_from_prod_countable_right fun z ↦ measurable_pi_apply z
    exact he.comp ((ih.mono (cloneFiltration.mono (Nat.le_succ k)) le_rfl).prodMk
      (measurable_clone_past_step (Nat.lt_succ_self k)).fst)

private lemma measurable_clone_past_time (b d : ℝ≥0) (n : ℕ) :
    Measurable[cloneFiltration n] (fun ω : Steps 1 ↦
      JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n) := by
  apply Finset.measurable_sum
  intro k hk
  have hkn := Finset.mem_range.mp hk
  exact (measurable_clone_past_step hkn).snd.div ((measurable_of_countable (cloneHold b d)).comp
    ((measurable_clone_past_state k).mono (cloneFiltration.mono hkn.le) le_rfl))

private noncomputable def cloneDiscount (b d : ℝ≥0) (n : ℕ) (ω : Steps 1) : ℝ :=
  exp (-(((b : ℝ) - d) * JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n)) *
    cloneSize (ctmcJumpChain (initialState 1) ω n)

private lemma cloneDiscount_nonneg (b d : ℝ≥0) (n : ℕ) (ω : Steps 1) :
    0 ≤ cloneDiscount b d n ω := by unfold cloneDiscount; positivity

private lemma measurable_cloneDiscount (b d : ℝ≥0) (n : ℕ) :
    Measurable[cloneFiltration n] (cloneDiscount b d n) :=
  (((measurable_clone_past_time b d n).const_mul _).neg.exp).mul
    ((measurable_of_countable _ : Measurable fun y : CloneState ↦ (cloneSize y : ℝ)).comp
      (measurable_clone_past_state n))

private lemma clone_lintegral_discount_sq_le {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (cloneDiscount b d n ω ^ 2) ∂exactMeasure (cloneRates b d) 1 ≤
      1 + cloneQuadratic b d := by
  refine le_of_eq_of_le ?_ (clone_lintegral_discounted_square_le hl n)
  apply lintegral_congr
  intro ω
  unfold cloneDiscount
  rw [mul_pow, ← Real.exp_nat_mul, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_pow (NNReal.coe_nonneg (cloneSize (ctmcJumpChain (initialState 1) ω n))),
    ENNReal.ofReal_coe_nnreal]
  congr 3
  ring

private lemma cloneDiscount_memLp {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) (n : ℕ) :
    MemLp (cloneDiscount b d n) 2 (exactMeasure (cloneRates b d) 1) := by
  have hm : Measurable (cloneDiscount b d n) :=
    (measurable_cloneDiscount b d n).mono (cloneFiltration.le n) le_rfl
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg (cloneDiscount b d n ω))]
  exact (clone_lintegral_discount_sq_le hl n).trans_lt (by simp)

private lemma cloneDiscount_succ (b d : ℝ≥0) (n : ℕ) (ω : Steps 1) :
    ENNReal.ofReal (cloneDiscount b d (n + 1) ω) =
      ENNReal.ofReal (exp (-(((b : ℝ) - d) *
        JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n))) *
        cloneDiscountStep b d (ctmcJumpChain (initialState 1) ω n) (ω n) := by
  unfold cloneDiscount cloneDiscountStep
  have hT : JumpHold.jumpTime (cloneHold b d) (initialState 1) ω (n + 1) =
      JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n +
        (ω n).2 / cloneHold b d (ctmcJumpChain (initialState 1) ω n) :=
    Finset.sum_range_succ _ _
  rw [hT]
  simp only [ctmcJumpChain]
  have h : -(((b : ℝ) - d) *
      (JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n +
        (ω n).2 / cloneHold b d (ctmcJumpChain (initialState 1) ω n))) =
      -(((b : ℝ) - d) * JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n) +
        (-(((b : ℝ) - d) * ((ω n).2 / cloneHold b d (ctmcJumpChain (initialState 1) ω n)))) := by
    ring
  change ENNReal.ofReal (exp _ * (cloneSize _ : ℝ)) = _
  rw [h, Real.exp_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, mul_assoc]

set_option maxHeartbeats 500000 in
-- The product measure and filtration require additional elaboration of measurable structures.
private lemma cloneDiscount_setIntegral {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d)
    (n : ℕ) (s : Set (Steps 1)) (hs : MeasurableSet[cloneFiltration n] s) :
    ∫ ω in s, cloneDiscount b d n ω ∂exactMeasure (cloneRates b d) 1 =
      ∫ ω in s, cloneDiscount b d (n + 1) ω ∂exactMeasure (cloneRates b d) 1 := by
  let μ := exactMeasure (cloneRates b d) 1
  let ν := JumpHold.stepMeasure (cloneKernel b d)
  let D (ω : Steps 1) := ENNReal.ofReal (exp (-(((b : ℝ) - d) *
    JumpHold.jumpTime (cloneHold b d) (initialState 1) ω n)))
  let Z (ω : Steps 1) := ctmcJumpChain (initialState 1) ω n
  let U (ω : Steps 1) := (s.indicator D ω, Z ω)
  have hDp : Measurable[cloneFiltration n] D :=
    ENNReal.measurable_ofReal.comp (((measurable_clone_past_time b d n).const_mul _).neg.exp)
  have hUp : Measurable[cloneFiltration n] U :=
    (hDp.indicator hs).prodMk (measurable_clone_past_state n)
  have hUm : Measurable U := hUp.mono (cloneFiltration.le n) le_rfl
  have hm : Measurable (fun ω : Steps 1 ↦ ω n) := measurable_pi_apply n
  have hi : IndepFun U (fun ω : Steps 1 ↦ ω n) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (ctmc_indep_infinitePi ν n) hUp.comap_le)
      (le_iSup₂ (f := fun k (_ : k ∈ Ici n) ↦
        MeasurableSpace.comap (fun ω : Steps 1 ↦ ω k) inferInstance) n (Set.mem_Ici.mpr le_rfl))
  have hjoint : μ.map (fun ω : Steps 1 ↦ (U ω, ω n)) = (μ.map U).prod ν := by
    rw [hi.map_prod_eq_prod_map_map hUm.aemeasurable hm.aemeasurable]
    congr 1
    exact Measure.infinitePi_map_eval _ n
  let G : (ℝ≥0∞ × CloneState) × ((CloneState → CloneState) × ℝ) → ℝ≥0∞ :=
    fun p ↦ p.1.1 * cloneDiscountStep b d p.1.2 p.2
  have hstep : Measurable (fun p : CloneState × ((CloneState → CloneState) × ℝ) ↦
      cloneDiscountStep b d p.1 p.2) :=
    measurable_from_prod_countable_right (cloneDiscountStep_measurable b d)
  have hG : Measurable G := measurable_fst.fst.mul
    (hstep.comp (measurable_fst.snd.prodMk measurable_snd))
  have hgu : ∀ z : ℝ≥0∞ × CloneState, ∫⁻ a, G (z, a) ∂ν = z.1 * cloneSize z.2 := by
    intro z
    simp only [G]
    rw [lintegral_const_mul _ (cloneDiscountStep_measurable b d z.2),
      clone_lintegral_discount_step hl]
  have hL : ∫⁻ ω, G (U ω, ω n) ∂μ = ∫⁻ ω, (U ω).1 * cloneSize (U ω).2 ∂μ := by
    rw [← lintegral_map hG (hUm.prodMk hm), hjoint, lintegral_prod _ hG.aemeasurable,
      lintegral_congr hgu, lintegral_map]
    · exact measurable_fst.mul
        ((measurable_of_countable (fun y : CloneState ↦ (cloneSize y : ℝ≥0∞))).comp measurable_snd)
    · exact hUm
  have hs' : MeasurableSet s := cloneFiltration.le n _ hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (cloneDiscount_nonneg b d n))
      ((measurable_cloneDiscount b d n).mono (cloneFiltration.le n) le_rfl).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (cloneDiscount_nonneg b d (n + 1)))
      ((measurable_cloneDiscount b d (n + 1)).mono (cloneFiltration.le (n + 1)) le_rfl
        ).aestronglyMeasurable, ← lintegral_indicator hs', ← lintegral_indicator hs']
  congr 1
  refine (lintegral_congr fun ω ↦ ?_).trans (hL.symm.trans (lintegral_congr fun ω ↦ ?_))
  · by_cases hω : ω ∈ s
    · simp only [indicator_of_mem hω, U, D, Z, cloneDiscount,
        ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_coe_nnreal]
    · simp [U, hω]
  · by_cases hω : ω ∈ s
    · simp only [indicator_of_mem hω, U, G, D, Z, cloneDiscount_succ]
    · simp [U, G, hω]

private lemma cloneDiscount_martingale {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) :
    Martingale (cloneDiscount b d) cloneFiltration (exactMeasure (cloneRates b d) 1) := by
  apply martingale_of_setIntegral_eq_succ
  · exact fun n ↦ (measurable_cloneDiscount b d n).stronglyMeasurable
  · exact fun n ↦ (cloneDiscount_memLp hl n).integrable (by norm_num)
  · exact cloneDiscount_setIntegral hl

private lemma cloneDiscount_envelope {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) :
    ∃ B : Steps 1 → ℝ, Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧
      Integrable B (exactMeasure (cloneRates b d) 1) ∧
      ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1, ∀ n, cloneDiscount b d n ω ≤ B ω := by
  let μ := exactMeasure (cloneRates b d) 1
  let f := cloneDiscount b d
  let M (n : ℕ) (ω : Steps 1) := (Finset.range (n + 1)).sup'
    Finset.nonempty_range_add_one (fun k ↦ |f k ω|)
  let S (ω : Steps 1) := ⨆ n, ENNReal.ofReal (M n ω ^ 2)
  have hm : ∀ n, Measurable (M n) := by
    intro n
    apply Finset.measurable_range_sup''
    intro k _
    simpa only [Real.norm_eq_abs] using
      ((measurable_cloneDiscount b d k).mono (cloneFiltration.le k) le_rfl).norm
  have hnonneg n ω : 0 ≤ M n ω := (abs_nonneg (f 0 ω)).trans
    (Finset.le_sup' (fun k ↦ |f k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hmono (ω : Steps 1) : Monotone (fun n ↦ ENNReal.ofReal (M n ω ^ 2)) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnonneg i ω) ?_ 2)
    exact Finset.sup'_mono (fun k ↦ |f k ω|)
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hij)) Finset.nonempty_range_add_one
  have hMi n : Integrable (fun ω ↦ M n ω ^ 2) μ := by
    refine (integrable_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (cloneDiscount_memLp hl k).integrable_sq).mono' (hm n |>.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun k ↦ |f k ω|)
    rw [show M n ω = |f k ω| from hkmax, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j ω)) hk
  have hbound : ∫⁻ ω, S ω ∂μ ≤ 4 * (1 + cloneQuadratic b d) := by
    change (∫⁻ ω, ⨆ n, ENNReal.ofReal (M n ω ^ 2) ∂μ) ≤ _
    rw [lintegral_iSup' (f := fun n ω ↦ ENNReal.ofReal (M n ω ^ 2))
      (fun n ↦ (ENNReal.measurable_ofReal.comp ((hm n).pow_const 2)).aemeasurable)
      (ae_of_all _ hmono)]
    refine iSup_le fun n ↦ ?_
    have h := (cloneDiscount_martingale hl).doob_sq_maximal_ineq (cloneDiscount_memLp hl) n
    rw [← ofReal_integral_eq_lintegral_ofReal (hMi n) (ae_of_all _ fun ω ↦ sq_nonneg (M n ω))]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ofReal_integral_eq_lintegral_ofReal (cloneDiscount_memLp hl n).integrable_sq
        (ae_of_all _ fun ω ↦ sq_nonneg (f n ω)), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (clone_lintegral_discount_sq_le hl n) _
  have hSm : Measurable S := Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp ((hm n).pow_const 2)
  have hfin : (∫⁻ ω, S ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.coe_ne_top⟩)) hbound
  refine ⟨fun ω ↦ 1 + (S ω).toReal, measurable_const.add hSm.ennreal_toReal,
    fun ω ↦ by positivity, (integrable_const _).add
      (integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hfin), ?_⟩
  filter_upwards [ae_lt_top hSm hfin] with ω hω n
  have hle : ENNReal.ofReal (f n ω ^ 2) ≤ S ω := by
    have hmax : |f n ω| ≤ M n ω :=
      Finset.le_sup' (fun k ↦ |f k ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [abs_of_nonneg (cloneDiscount_nonneg b d n ω)] at hmax
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (cloneDiscount_nonneg b d n ω) hmax 2))
  have hle' := ENNReal.toReal_mono hω.ne hle
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hle'
  nlinarith [sq_nonneg (f n ω - 1 / 2)]

private lemma clone_kernel_support {b d : ℝ≥0} {z y : CloneState} (hz : z 0 = 0)
    (hy : y ∈ (cloneKernel b d z).support) : y 0 = 0 ∧ y 1 ≤ z 1 + 1 := by
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · rw [show cloneKernel b d z = PMF.pure z from
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.support_pure] at hy
    obtain rfl : y = z := hy
    exact ⟨hz, Nat.le_succ _⟩
  · unfold cloneKernel EventJumpHold.jumpPMF at hy
    rw [dite_eq_right h, PMF.support_map, Set.mem_image] at hy
    obtain ⟨⟨k, i⟩, hk, rfl⟩ := hy
    have hrate : eventRate (cloneRates b d) 1 (k, i) z ≠ 0 := by
      intro he
      apply hk
      simp [EventJumpHold.eventPMF, he]
    fin_cases k <;> fin_cases i <;> norm_num [eventRate, cloneRates, hz] at hrate
    all_goals norm_num [eventSucc, hz, Function.update_apply]
    omega

private lemma clone_chain_support {b d : ℝ≥0} :
    ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1, ∀ n,
      ctmcJumpChain (initialState 1) ω n 0 = 0 ∧
        ctmcJumpChain (initialState 1) ω (n + 1) 1 ≤ ctmcJumpChain (initialState 1) ω n 1 + 1 := by
  filter_upwards [JumpHold.ae_step_mem_support (cloneKernel b d)] with ω hw
  have hz n : ctmcJumpChain (initialState 1) ω n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (clone_kernel_support ih (hw n _)).1
  exact fun n ↦ ⟨hz n, (clone_kernel_support (hz n) (hw n _)).2⟩

private lemma clone_path_limit {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) {W B : Steps 1 → ℝ}
    (hW : ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1,
      Tendsto (fun n ↦ cloneDiscount b d n ω) atTop (𝓝 (W ω)))
    (hB : ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1, ∀ n, cloneDiscount b d n ω ≤ B ω) :
    ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1,
      (Tendsto (fun t ↦ (cellCount (cloneRates b d) 1 1 ω t : ℝ) / exp (((b : ℝ) - d) * t))
        atTop (𝓝 (W ω))) ∧
      ∀ t, 0 ≤ t → (cellCount (cloneRates b d) 1 1 ω t : ℝ) / exp (((b : ℝ) - d) * t) ≤ B ω := by
  filter_upwards [hW, hB, ae_clone_nonexplosion b d, clone_chain_support (b := b) (d := d),
    JumpHold.ae_clock_nonneg (cloneKernel b d)] with ω hω hBω hTimes hchain hE
  let l := (b : ℝ) - d
  let T := JumpHold.jumpTime (cloneHold b d) (initialState 1) ω
  let Y := ctmcJumpChain (initialState 1) ω
  have hmono : Monotone T := monotone_nat_of_le_succ fun n ↦ by
    unfold T JumpHold.jumpTime
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (hE n) (cloneHold_pos b d _).le)
  have hex (t : ℝ) : ∃ n, t < T (n + 1) := by
    obtain ⟨n, hn⟩ := (hTimes.eventually_gt_atTop t).exists
    exact ⟨n, hn.trans_le (hmono (Nat.le_succ n))⟩
  let k (t : ℝ) := Nat.find (hex t)
  have hk2 t : t < T (k t + 1) := Nat.find_spec (hex t)
  have hk1 (t : ℝ) (ht : 0 ≤ t) : T (k t) ≤ t := by
    rcases hk : k t with _ | j
    · simpa [T, JumpHold.jumpTime] using ht
    · exact le_of_not_gt (Nat.find_min (hex t) (show j < k t by omega))
  have hk : Tendsto k atTop atTop := tendsto_atTop_atTop.2 fun n ↦ by
    refine ⟨T n, fun t ht ↦ ?_⟩
    by_contra! hn
    exact (not_lt_of_ge (le_trans (hmono (by omega : k t + 1 ≤ n)) ht)) (hk2 t)
  have hfun t (ht : 0 ≤ t) : cellCount (cloneRates b d) 1 1 ω t = Y (k t) 1 := by
    change JumpHold.path (cloneHold b d) (initialState 1) ω t 1 = Y (k t) 1
    rw [JumpHold.path_eq_ctmcJumpChain (cloneHold_pos b d) hE (hk1 t ht) (hk2 t)]
  have hD n : cloneDiscount b d n ω = exp (-(l * T n)) * (Y n 1 : ℝ) := by
    simp [cloneDiscount, l, T, Y, cloneSize, (hchain n).1]
  have hupper t (ht : 0 ≤ t) :
      (cellCount (cloneRates b d) 1 1 ω t : ℝ) / exp (l * t) ≤ cloneDiscount b d (k t) ω := by
    rw [hfun t ht, hD, div_eq_mul_inv, ← Real.exp_neg, mul_comm (↑(Y (k t) 1) : ℝ)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (hk1 t ht) hl.le))) (Nat.cast_nonneg _)
  refine ⟨?_, fun t ht ↦ (hupper t ht).trans (hBω (k t))⟩
  have hk' : Tendsto (fun t ↦ k t + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hk
  have hT' : Tendsto (fun t ↦ T (k t + 1)) atTop atTop := hTimes.comp hk'
  have happ : Tendsto (fun t : ℝ ↦ exp (-(l * T (k t + 1)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t ↦ -(l * T (k t + 1))) atTop atBot := by
      simpa only [neg_mul] using hT'.const_mul_atTop_of_neg (neg_neg_of_pos hl)
    exact tendsto_exp_atBot.comp hneg
  have hlow : Tendsto (fun t : ℝ ↦ cloneDiscount b d (k t + 1) ω - exp (-(l * T (k t + 1))))
      atTop (𝓝 (W ω)) := by
    simpa only [Function.comp_apply, sub_zero] using (hω.comp hk').sub happ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hω.comp hk) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hfun t ht, hD, div_eq_mul_inv, ← Real.exp_neg, mul_comm (↑(Y (k t) 1) : ℝ)]
    have hY : (Y (k t + 1) 1 : ℝ) ≤ (Y (k t) 1 : ℝ) + 1 := by
      exact_mod_cast (hchain (k t)).2
    calc
      _ ≤ exp (-(l * T (k t + 1))) * (Y (k t) 1 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hY (exp_pos (-(l * T (k t + 1)))).le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (hk2 t).le hl.le))) (Nat.cast_nonneg _)
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hupper t ht

private lemma cloneDiscount_mean {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) (n : ℕ) :
    ∫ ω, cloneDiscount b d n ω ∂exactMeasure (cloneRates b d) 1 = 1 := by
  have h := ((cloneDiscount_martingale hl).setIntegral_eq (Nat.zero_le n)
    (s := Set.univ) MeasurableSet.univ).symm
  simpa [setIntegral_univ, cloneDiscount, cloneSize, initialState, ctmcJumpChain,
    JumpHold.jumpTime] using h

private lemma cloneDiscount_limit {b d : ℝ≥0} (hl : 0 < (b : ℝ) - d) {B : Steps 1 → ℝ}
    (hBi : Integrable B (exactMeasure (cloneRates b d) 1))
    (hB : ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1, ∀ n, cloneDiscount b d n ω ≤ B ω) :
    ∃ W : Steps 1 → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      Integrable W (exactMeasure (cloneRates b d) 1) ∧
      (∫ ω, W ω ∂exactMeasure (cloneRates b d) 1) = 1 ∧
      ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1,
        Tendsto (fun n ↦ cloneDiscount b d n ω) atTop (𝓝 (W ω)) := by
  let μ := exactMeasure (cloneRates b d) 1
  let f := cloneDiscount b d
  let Y := cloneFiltration.limitProcess f μ
  have hm := cloneDiscount_martingale hl
  have hnorm n : eLpNorm (f n) 1 μ = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable n)]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (cloneDiscount_nonneg b d n _)]
    rw [cloneDiscount_mean hl n, ENNReal.ofReal_one]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (Y ω)) :=
    hm.submartingale.ae_tendsto_limitProcess ((iSup_le fun n ↦ (hnorm n).le).trans_lt
      ENNReal.one_lt_top)
  have hYm : Measurable Y := (Filtration.stronglyMeasurable_limitProcess.mono
    (iSup_le fun n ↦ cloneFiltration.le n)).measurable
  let W (ω : Steps 1) := max 0 (Y ω)
  have hWlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (W ω)) := by
    filter_upwards [hlim] with ω hω
    have hpos : 0 ≤ Y ω := ge_of_tendsto' hω (cloneDiscount_nonneg b d · ω)
    simpa only [W, max_eq_right hpos] using hω
  have hWm : Measurable W := measurable_const.max hYm
  have hW0 (ω : Steps 1) : 0 ≤ W ω := le_max_left _ _
  have hWi : Integrable W μ := by
    apply hBi.mono' hWm.aestronglyMeasurable
    filter_upwards [hWlim, hB] with ω hω hBω
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)]
    exact le_of_tendsto' hω hBω
  have hmean : Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, W ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun n ↦ (hm.integrable n).aestronglyMeasurable)
    · exact Eventually.of_forall fun n ↦ hB.mono fun ω hω ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (cloneDiscount_nonneg b d n ω)] using hω n
    · exact hBi
    · exact hWlim
  refine ⟨W, hWm, hW0, hWi, tendsto_nhds_unique hmean ?_, hWlim⟩
  simp [f, μ, cloneDiscount_mean hl]

/-! ### Weighted averages and seed counts -/

private lemma sum_mul_eq_abel (a Y : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, a k * Y k = a n * ∑ k ∈ range n, Y k +
      ∑ k ∈ range n, (a k - a (k + 1)) * ∑ j ∈ range (k + 1), Y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun k ↦ (a k - a (k + 1)) * _), sum_range_succ Y]
    ring

private lemma tendsto_weighted_average {a X : ℕ → ℝ} {μ : ℝ} (ha : Antitone a)
    (hA : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop atTop)
    (hX : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, X k) / n) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ (∑ k ∈ range n, a k * X k) / ∑ k ∈ range n, a k) atTop (𝓝 μ) := by
  let A := fun n ↦ ∑ k ∈ range n, a k
  let Y := fun k ↦ X k - μ
  let S := fun n ↦ ∑ k ∈ range n, Y k
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k
    by_contra! h
    have hle : ∀ n, k ≤ n → a n ≤ a k := fun n hn ↦ ha hn
    have hbound : ∀ n, A (k + n) ≤ A k + n * a k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [A] at ih ⊢
        rw [← add_assoc, sum_range_succ]
        push_cast
        linarith [hle (k + n) (by omega)]
    have hlim : Tendsto (fun n : ℕ ↦ A k + n * a k) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h)
    have h2 : Tendsto (fun n ↦ A (n + k)) atTop atTop := hA.comp (tendsto_add_atTop_nat k)
    obtain ⟨n, hn1, hn2⟩ := ((h2.eventually_gt_atTop 0).and
      (hlim.eventually_lt_atBot 0)).exists
    have := hbound n
    rw [Nat.add_comm] at this
    linarith
  have hS : Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 0) := by
    have h2 := hX.sub_const μ
    rw [sub_self] at h2
    refine h2.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [S, Y, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have htel (n : ℕ) : a n + ∑ k ∈ range n, (a k - a (k + 1)) = a 0 := by
    have := Finset.sum_range_sub' a n
    linarith
  have hA' (n : ℕ) : A n = a n * n + ∑ k ∈ range n, (a k - a (k + 1)) * (k + 1) := by
    simpa [A] using sum_mul_eq_abel a (fun _ ↦ 1) n
  have hkey : ∀ η > 0, ∃ C, ∀ n, |∑ k ∈ range n, a k * Y k| ≤ η * A n + C := by
    intro η hη
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hS) η hη)
    let C₀ := ∑ k ∈ range m, |S k|
    have hSb : ∀ k : ℕ, |S k| ≤ η * k + C₀ := by
      intro k
      by_cases hk : m ≤ k
      · have h := hm k hk
        rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at h
        have : 0 ≤ C₀ := sum_nonneg fun _ _ ↦ abs_nonneg _
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          simp [S, this]
        · have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
          rw [div_lt_iff₀ hk0] at h
          linarith
      · have h1 : |S k| ≤ C₀ :=
          single_le_sum (f := fun k ↦ |S k|) (fun _ _ ↦ abs_nonneg _)
            (mem_range.2 (lt_of_not_ge hk))
        have : 0 ≤ η * k := by positivity
        linarith
    refine ⟨C₀ * a 0, fun n ↦ ?_⟩
    rw [sum_mul_eq_abel]
    have hd : ∀ k, 0 ≤ a k - a (k + 1) := fun k ↦ sub_nonneg.2 (ha (Nat.le_succ k))
    calc |a n * S n + ∑ k ∈ range n, (a k - a (k + 1)) * S (k + 1)|
        ≤ a n * |S n| + ∑ k ∈ range n, (a k - a (k + 1)) * |S (k + 1)| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (ha0 n)]
          · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_))
            rw [abs_mul, abs_of_nonneg (hd k)]
      _ ≤ a n * (η * n + C₀) + ∑ k ∈ range n, (a k - a (k + 1)) * (η * (k + 1 : ℕ) + C₀) :=
          add_le_add (mul_le_mul_of_nonneg_left (hSb n) (ha0 n))
            (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hSb (k + 1)) (hd k))
      _ = η * A n + C₀ * a 0 := by
          rw [hA', ← htel n]
          have e1 : ∑ k ∈ range n, (a k - a (k + 1)) * (η * (k + 1 : ℕ) + C₀) =
              η * ∑ k ∈ range n, (a k - a (k + 1)) * (k + 1) +
                C₀ * ∑ k ∈ range n, (a k - a (k + 1)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring
          rw [e1]
          ring
  have hY : Tendsto (fun n ↦ (∑ k ∈ range n, a k * Y k) / A n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C, hC⟩ := hkey (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hA.eventually_gt_atTop 0).and
      (hA.eventually_gt_atTop (2 * |C| / ε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hpos, hbig⟩ := hN n hn
    change 0 < A n at hpos
    change 2 * |C| / ε < A n at hbig
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hbig
    have := hC n
    have := le_abs_self C
    nlinarith
  have heq : ∀ n, 0 < A n →
      (∑ k ∈ range n, a k * X k) / A n = (∑ k ∈ range n, a k * Y k) / A n + μ := by
    intro n hn
    have : ∑ k ∈ range n, a k * X k = ∑ k ∈ range n, a k * Y k + μ * A n := by
      simp only [A]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by simp only [Y]; ring
    rw [this]
    field_simp
  have h3 := hY.add_const μ
  rw [zero_add] at h3
  exact h3.congr' ((hA.eventually_gt_atTop 0).mono fun n hn ↦ (heq n hn).symm)

private lemma lt_ncard_iff {S : ℕ → ℝ} (hS : Monotone S) (hlim : Tendsto S atTop atTop)
    (u : ℝ) (k : ℕ) : k < {n : ℕ | S n ≤ u}.ncard ↔ S k ≤ u := by
  classical
  have hex : ∃ n, ¬ S n ≤ u := by
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop u).exists
    exact ⟨n, not_le.2 hn⟩
  obtain ⟨N, hN, hmin⟩ : ∃ N, ¬ S N ≤ u ∧ ∀ n < N, S n ≤ u :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn ↦ not_not.1 (Nat.find_min hex hn)⟩
  have hiff : ∀ n, S n ≤ u ↔ n < N := by
    intro n
    constructor
    · intro hn
      by_contra! h
      exact hN ((hS h).trans hn)
    · exact hmin n
  have hset : {n : ℕ | S n ≤ u} = ↑(Finset.range N) := by
    ext n
    simp [hiff]
  rw [hset, Set.ncard_coe_finset, Finset.card_range, hiff]

private noncomputable def seedCount (f : ℝ → ℝ) (e : ℕ → ℝ) (t : ℝ) : ℕ :=
  PoissonProcess.count gap (∫ s in 0..t, f s).toNNReal e

private lemma monotone_arrival {e : ℕ → ℝ} (he : ∀ i, 0 < e i) :
    Monotone (fun k ↦ PoissonProcess.arrivalTime gap (k + 1) e) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  simp only [PoissonProcess.arrivalTime]
  rw [sum_range_succ _ (k + 1)]
  exact le_add_of_nonneg_right (he _).le

private lemma tendsto_arrival {e : ℕ → ℝ}
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop) :
    Tendsto (fun k ↦ PoissonProcess.arrivalTime gap (k + 1) e) atTop atTop :=
  hS.comp (tendsto_add_atTop_nat 1)

private lemma lt_seedCount_iff {f : ℝ → ℝ} {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop)
    {t : ℝ} (ht : 0 ≤ ∫ s in 0..t, f s) (k : ℕ) :
    k < seedCount f e t ↔ PoissonProcess.arrivalTime gap (k + 1) e ≤ ∫ s in 0..t, f s := by
  have h := lt_ncard_iff (monotone_arrival he) (tendsto_arrival hS)
    ((∫ s in 0..t, f s).toNNReal : ℝ) k
  unfold seedCount PoissonProcess.count
  rw [h, Real.coe_toNNReal _ ht]

private lemma seedTime_le_iff_lt_seedCount {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : seedTime f e k ≤ t ↔ k < seedCount f e t := by
  rw [seedTime_le_iff hf hf0 hdiv e k ht, lt_seedCount_iff he hS
    (intervalIntegral.integral_nonneg ht fun s hs ↦ hf0 s hs.1)]

private lemma monotone_seedTime {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i) : Monotone (seedTime f e) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h0 := seedTime_nonneg f e (k + 1)
  rw [seedTime_le_iff hf hf0 hdiv e k h0]
  exact (monotone_arrival he (Nat.le_succ k)).trans
    ((seedTime_le_iff hf hf0 hdiv e (k + 1) h0).1 le_rfl)

private lemma monotoneOn_seedCount {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hdiv : Tendsto (fun t ↦ ∫ s in 0..t, f s) atTop atTop)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop) :
    MonotoneOn (fun t ↦ (seedCount f e t : ℝ)) (Ici 0) := by
  intro s hs t _ hst
  simp only [Nat.cast_le]
  by_contra! h
  have h1 := (seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS hs (seedCount f e t)).2 h
  have h2 := (seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS (le_trans hs hst)
    (seedCount f e t)).1 (h1.trans hst)
  exact lt_irrefl _ h2

private lemma seededClones_eq_sum {f : ℝ → ℝ} {b d : ℝ≥0} {ω : SeedInput}
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (he : ∀ i, 0 < ω.1 i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n ω.1) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    seededClones f b d ω t = ∑ k ∈ range (seedCount f ω.1 t),
      (cellCount (cloneRates b d) 1 1 (ω.2 k) (t - seedTime f ω.1 k) : ℝ) := by
  have hA : 0 ≤ ∫ s in 0..t, f s := intervalIntegral.integral_nonneg ht fun s hs ↦ hf0 s hs.1
  unfold seededClones
  rw [tsum_eq_sum (s := range (seedCount f ω.1 t))]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left ((lt_seedCount_iff he hS hA k).1 (mem_range.1 hk))]
  · intro k hk
    exact ite_eq_right fun h ↦ hk (mem_range.2 ((lt_seedCount_iff he hS hA k).2 h))

private lemma tendsto_seedCount_div {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) {e : ℕ → ℝ}
    (hN : Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1)) :
    Tendsto (fun t ↦ (seedCount f e t : ℝ) / (t ^ r * exp (δ * t))) atTop (𝓝 (x / δ)) := by
  have hA := tendsto_cumulative_atTop hf hx hδ hr hlim
  have hrate := hN.comp (Real.tendsto_toNNReal_atTop.comp hA)
  have h := hrate.mul (tendsto_cumulative hf hδ hr hlim)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hA.eventually_gt_atTop 0] with t hAt
  simp only [Function.comp_apply, seedCount, Real.coe_toNNReal _ hAt.le]
  field_simp

private lemma tendsto_norm_atTop {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    Tendsto (fun t : ℝ ↦ t ^ r * exp (δ * t)) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_rpow ht hr)

private lemma tendsto_norm_shift {δ r : ℝ} (a : ℝ) :
    Tendsto (fun t : ℝ ↦ ((t - a) ^ r * exp (δ * (t - a))) / (t ^ r * exp (δ * t))) atTop
      (𝓝 (exp (-(δ * a)))) := by
  have h1 : Tendsto (fun t : ℝ ↦ ((t - a) / t) ^ r) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ ↦ (t - a) / t) atTop (𝓝 1) := by
      have h' : Tendsto (fun t : ℝ ↦ 1 - a / t) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.const_div_atTop a)
      rw [sub_zero] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp
    simpa using h.rpow_const (Or.inl one_ne_zero)
  have h2 := h1.mul_const (exp (-(δ * a)))
  rw [one_mul] at h2
  apply h2.congr'
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop (0 : ℝ)] with t hta ht
  have hta' : 0 ≤ t - a := by linarith
  rw [div_rpow hta' ht.le, show δ * (t - a) = δ * t + -(δ * a) by ring, exp_add]
  have : 0 < t ^ r := rpow_pos_of_pos ht r
  field_simp

private lemma tendsto_seedCount_shift {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) {e : ℕ → ℝ}
    (hN : Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1)) (a : ℝ) :
    Tendsto (fun t ↦ (seedCount f e (t - a) : ℝ) / seedCount f e t) atTop
      (𝓝 (exp (-(δ * a)))) := by
  have hc := tendsto_seedCount_div hf hx hδ hr hlim hN
  have hca := hc.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  have hxd : x / δ ≠ 0 := (div_pos hx hδ).ne'
  have h := (hca.div hc hxd).mul (tendsto_norm_shift (δ := δ) (r := r) a)
  rw [div_self hxd, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop a,
    hc.eventually (eventually_gt_nhds (div_pos hx hδ))] with t ht hta hpos
  have hn1 : 0 < t ^ r * exp (δ * t) := by positivity
  have hn2 : 0 < (t - a) ^ r * exp (δ * (t - a)) := by
    have : 0 < t - a := by linarith
    positivity
  have hpos' : (0 : ℝ) < seedCount f e t := by
    have := (div_pos_iff.1 hpos).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.2 hn1.le))
    exact this
  simp only [Pi.div_apply, Function.comp_apply, id, ← sub_eq_add_neg]
  field_simp

private lemma sum_exp_neg_eq {T : ℕ → ℝ} {cnt : ℝ → ℕ} (hT : ∀ k, 0 ≤ T k)
    (hcnt : ∀ s, 0 ≤ s → ∀ k, T k ≤ s ↔ k < cnt s) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ range (cnt t), exp (-(c * T k)) =
      exp (-(c * t)) * cnt t + ∫ s in 0..t, c * exp (-(c * s)) * cnt s := by
  let g : ℝ → ℝ := fun s ↦ c * exp (-(c * s))
  have hg : Continuous g := by fun_prop
  have hderiv (s : ℝ) : HasDerivAt (fun s ↦ -exp (-(c * s))) (g s) s := by
    have h : HasDerivAt (fun s ↦ -(c * s)) (-c) s := by
      have h0 := ((hasDerivAt_id s).const_mul c).neg
      simp only [mul_one] at h0
      exact h0
    have h2 := h.exp.neg
    convert h2 using 1
    simp only [g]
    ring
  have hk (k : ℕ) (hk : k < cnt t) : exp (-(c * T k)) =
      exp (-(c * t)) + ∫ s in 0..t, (Ioi (T k)).indicator g s := by
    have hTt : T k ≤ t := (hcnt t ht k).2 hk
    have hI : ∫ s in T k..t, g s = exp (-(c * T k)) - exp (-(c * t)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hg.intervalIntegrable _ _)]
      ring
    have hset : Ioc 0 t ∩ Ioi (T k) = Ioc (T k) t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(hT k).trans_lt h1, h2⟩, h1⟩
    rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioi, hset,
      ← intervalIntegral.integral_of_le hTt, hI]
    ring
  have hint (k : ℕ) : IntervalIntegrable ((Ioi (T k)).indicator g) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    exact ((hg.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Ioi
  rw [sum_congr rfl fun k hk' ↦ hk k (mem_range.1 hk'), sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_comm, ← intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
  congr 1
  apply intervalIntegral.integral_congr_ae
  have hnull : ∀ᵐ s ∂volume, s ∉ Set.range T :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.countable_range T).measure_zero volume)
  filter_upwards [hnull] with s hs hsI
  rw [uIoc_of_le ht] at hsI
  have hs0 : 0 ≤ s := hsI.1.le
  have hiff (k : ℕ) : T k < s ↔ k < cnt s := by
    rw [← hcnt s hs0 k]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h fun he ↦ hs ⟨k, he⟩⟩
  have hsub : ∀ k, k < cnt s → k < cnt t := fun k hk ↦
    (hcnt t ht k).1 (((hcnt s hs0 k).2 hk).trans hsI.2)
  have hind : ∀ k, (Ioi (T k)).indicator g s = if k < cnt s then g s else 0 := by
    intro k
    simp only [indicator_apply, Set.mem_Ioi, hiff]
  rw [sum_congr rfl fun k _ ↦ hind k]
  rw [← sum_filter, show (range (cnt t)).filter (· < cnt s) = range (cnt s) by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub k h, h⟩⟩, sum_const, card_range, nsmul_eq_mul]
  simp only [g]
  ring

private lemma tendsto_weight_critical {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) {e : ℕ → ℝ}
    (he : ∀ i, 0 < e i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop)
    (hN : Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1)) :
    Tendsto (fun t ↦ (∑ k ∈ range (seedCount f e t), exp (-(δ * seedTime f e k))) /
      t ^ (r + 1)) atTop (𝓝 (x / (r + 1))) := by
  have hdiv := tendsto_cumulative_atTop hf hx hδ hr hlim
  have hc := tendsto_seedCount_div hf hx hδ hr hlim hN
  have hmono := monotoneOn_seedCount hf hf0 hdiv he hS
  have hcI : ∀ a b, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ (seedCount f e t : ℝ)) volume a b := by
    intro a b ha hab
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hmono.mono fun s hs ↦ ha.trans hs.1
  have h1 := tendsto_source_critical hcI hr hc
  have h2 : Tendsto (fun t : ℝ ↦ exp (-(δ * t)) * seedCount f e t / t ^ (r + 1)) atTop
      (𝓝 0) := by
    have h := hc.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [rpow_add ht, rpow_one, exp_neg]
    field_simp
  have h3 := h2.add (h1.const_mul δ)
  rw [zero_add, show δ * (x / δ / (r + 1)) = x / (r + 1) by field_simp] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [sum_exp_neg_eq (seedTime_nonneg f e) (fun s hs k ↦
    seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS hs k) δ ht]
  rw [add_div, mul_div_assoc', ← intervalIntegral.integral_const_mul]
  congr 1
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma tendsto_weight_tail {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    {x δ r ε : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r) (hε : ε < δ)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) {e : ℕ → ℝ}
    (he : ∀ i, 0 < e i)
    (hS : Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop)
    (hN : Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1))
    (a : ℝ) :
    Tendsto (fun t ↦ exp (ε * t) *
      (∑ k ∈ range (seedCount f e (t - a)), exp (-(ε * seedTime f e k))) / seedCount f e t)
      atTop (𝓝 (exp (-((δ - ε) * a)) * (δ / (δ - ε)))) := by
  have hdiv := tendsto_cumulative_atTop hf hx hδ hr hlim
  have hc := tendsto_seedCount_div hf hx hδ hr hlim hN
  have hmono := monotoneOn_seedCount hf hf0 hdiv he hS
  have hcI : ∀ a b, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ (seedCount f e t : ℝ)) volume a b := by
    intro a b ha hab
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hmono.mono fun s hs ↦ ha.trans hs.1
  have hδε : 0 < δ - ε := sub_pos.2 hε
  let P : ℝ → ℝ := fun s ↦ ∑ k ∈ range (seedCount f e s), exp (-(ε * seedTime f e k))
  have hP : Tendsto (fun s ↦ P s / (s ^ r * exp ((δ - ε) * s))) atTop (𝓝 (x / (δ - ε))) := by
    have h1 := tendsto_source_subcritical hcI hr hε hc
    have h3 := hc.add (h1.const_mul ε)
    rw [show x / δ + ε * (x / δ / (δ - ε)) = x / (δ - ε) by field_simp; ring] at h3
    apply h3.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [P]
    rw [sum_exp_neg_eq (seedTime_nonneg f e) (fun s hs k ↦
      seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS hs k) ε hs]
    rw [add_div, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    have hexp : exp ((δ - ε) * s) = exp (δ * s) * exp (-(ε * s)) := by
      rw [← exp_add]; ring_nf
    congr 1
    · rw [hexp]
      have : 0 < exp (-(ε * s)) := exp_pos _
      field_simp
    · congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hPa := hP.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  have hxd : 0 < x / δ := div_pos hx hδ
  have h := (hPa.mul (tendsto_norm_shift (δ := δ) (r := r) a)).div hc hxd.ne'
  have hlimval : x / (δ - ε) * exp (-(δ * a)) / (x / δ) * exp (ε * a) =
      exp (-((δ - ε) * a)) * (δ / (δ - ε)) := by
    rw [show -((δ - ε) * a) = -(δ * a) + ε * a by ring, exp_add]
    field_simp
  rw [← hlimval]
  have h' := h.mul_const (exp (ε * a))
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop a,
    hc.eventually (eventually_gt_nhds hxd)] with t ht hta hpos
  have hn1 : 0 < t ^ r * exp (δ * t) := by positivity
  have hta' : 0 < t - a := by linarith
  have hn2 : 0 < (t - a) ^ r := rpow_pos_of_pos hta' r
  have hpos' : (0 : ℝ) < seedCount f e t := by
    rcases div_pos_iff.1 hpos with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 hn1.le)
  simp only [Function.comp_apply, id, ← sub_eq_add_neg]
  change P (t - a) / ((t - a) ^ r * exp ((δ - ε) * (t - a))) *
      ((t - a) ^ r * exp (δ * (t - a)) / (t ^ r * exp (δ * t))) /
      (seedCount f e t / (t ^ r * exp (δ * t))) * exp (ε * a) =
    exp (ε * t) * P (t - a) / seedCount f e t
  have e1 : exp (δ * (t - a)) = exp ((δ - ε) * (t - a)) * exp (ε * t) / exp (ε * a) := by
    rw [eq_div_iff (exp_pos _).ne', ← exp_add, ← exp_add]
    ring_nf
  rw [e1]
  field_simp

private lemma tendsto_of_forall_bounds {F : ℝ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ (lo up : ℝ → ℝ) (l u : ℝ), L - ε < l ∧ u < L + ε ∧
      Tendsto lo atTop (𝓝 l) ∧ Tendsto up atTop (𝓝 u) ∧
      ∀ᶠ t in atTop, lo t ≤ F t ∧ F t ≤ up t) :
    Tendsto F atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨lo, up, l, u, hl, hu, hlo, hup, hb⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hlo.eventually (eventually_gt_nhds hl)).and
    (hup.eventually (eventually_lt_nhds hu))).and hb)
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma ae_good_seeds (b d : ℝ≥0) :
    ∀ᵐ ω ∂seedInputMeasure b d, (∀ i, 0 < ω.1 i) ∧
      Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n ω.1) atTop atTop ∧
      Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u ω.1 : ℝ) / u) atTop (𝓝 1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hpos := PoissonProcess.ae_interarrival_pos (r := 1) one_pos hasLaw_gap
  have hfirst : (seedInputMeasure b d).map Prod.fst = gaps := by
    rw [seedInputMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  have h : ∀ᵐ e ∂gaps, (∀ i, 0 < e i) ∧
      Tendsto (fun n ↦ PoissonProcess.arrivalTime gap n e) atTop atTop ∧
      Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1) := by
    filter_upwards [hpos, ae_seed_count] with e h1 h2
    exact ⟨h1, h2⟩
  exact ae_of_ae_map measurable_fst.aemeasurable (hfirst.symm ▸ h)

private lemma ae_cesaro_clone {b d : ℝ≥0} {G : Steps 1 → ℝ} (hm : Measurable G)
    (hi : Integrable G (exactMeasure (cloneRates b d) 1)) :
    ∀ᵐ ω ∂seedInputMeasure b d, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, G (ω.2 k)) / n) atTop
      (𝓝 (∫ y, G y ∂exactMeasure (cloneRates b d) 1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let μ := exactMeasure (cloneRates b d) 1
  let ν := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X (k : ℕ) (α : ℕ → Steps 1) : ℝ := G (α k)
  have hX (k : ℕ) : HasLaw (X k) (μ.map G) ν := by
    refine ⟨(hm.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
    rw [show X k = G ∘ fun α ↦ α k from rfl, ← Measure.map_map hm (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
  have hEval (k : ℕ) : HasLaw (fun α : ℕ → Steps 1 ↦ α k) μ ν :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  have hind : iIndepFun X ν := iIndepFun_infinitePi (X := fun _ ↦ G) (fun _ ↦ hm)
  have hs := strong_law_ae_real X ((hEval 0).integrable_comp hi)
    (fun _ _ hij ↦ hind.indepFun hij) (fun k ↦ (hX k).identDistrib (hX 0))
  have hmean : ∫ α, X 0 α ∂ν = ∫ y, G y ∂μ := by
    change (∫ α, (G ∘ fun α ↦ α 0) α ∂ν) = _
    rw [(hEval 0).integral_comp hm.aestronglyMeasurable]
  rw [hmean] at hs
  have hmap : (seedInputMeasure b d).map Prod.snd = ν := by
    rw [seedInputMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  refine ae_of_ae_map (p := fun α : ℕ → Steps 1 ↦ Tendsto
    (fun n : ℕ ↦ (∑ k ∈ range n, G (α k)) / n) atTop (𝓝 (∫ y, G y ∂μ)))
    measurable_snd.aemeasurable ?_
  rw [hmap]
  exact hs

private noncomputable abbrev cloneTime (b d : ℝ≥0) (y : Steps 1) (n : ℕ) : ℝ :=
  JumpHold.jumpTime (cloneHold b d) (initialState 1) y n

private abbrev cloneCount (y : Steps 1) (n : ℕ) : ℕ := ctmcJumpChain (initialState 1) y n 1

private lemma clone_kernel_support' {b d : ℝ≥0} {z y : CloneState} (hz : z 0 = 0)
    (hy : y ∈ (cloneKernel b d z).support) : y 0 = 0 ∧ y 1 ≤ z 1 + 1 ∧ z 1 ≤ y 1 + 1 := by
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · rw [show cloneKernel b d z = PMF.pure z from
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.support_pure] at hy
    obtain rfl : y = z := hy
    exact ⟨hz, Nat.le_succ _, Nat.le_succ _⟩
  · unfold cloneKernel EventJumpHold.jumpPMF at hy
    rw [dite_eq_right h, PMF.support_map, Set.mem_image] at hy
    obtain ⟨⟨k, i⟩, hk, rfl⟩ := hy
    have hrate : eventRate (cloneRates b d) 1 (k, i) z ≠ 0 := by
      intro he
      apply hk
      simp [EventJumpHold.eventPMF, he]
    fin_cases k <;> fin_cases i <;> norm_num [eventRate, cloneRates, hz] at hrate
    all_goals norm_num [eventSucc, hz, Function.update_apply]
    all_goals omega

private lemma ae_clone_good (b d : ℝ≥0) : ∀ᵐ y ∂exactMeasure (cloneRates b d) 1,
    Tendsto (cloneTime b d y) atTop atTop ∧ Monotone (cloneTime b d y) ∧
    (∀ n, ctmcJumpChain (initialState 1) y n 0 = 0) ∧
    (∀ n, cloneCount y (n + 1) ≤ cloneCount y n + 1 ∧
      cloneCount y n ≤ cloneCount y (n + 1) + 1) ∧
    ∀ u, 0 ≤ u → ∃ k, cloneTime b d y k ≤ u ∧ u < cloneTime b d y (k + 1) ∧
      cellCount (cloneRates b d) 1 1 y u = cloneCount y k := by
  filter_upwards [ae_clone_nonexplosion b d, JumpHold.ae_step_mem_support (cloneKernel b d),
    JumpHold.ae_clock_nonneg (cloneKernel b d)] with y hTimes hw hE
  have hz n : ctmcJumpChain (initialState 1) y n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (clone_kernel_support' ih (hw n _)).1
  have hmono : Monotone (cloneTime b d y) := monotone_nat_of_le_succ fun n ↦ by
    unfold cloneTime JumpHold.jumpTime
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (hE n) (cloneHold_pos b d _).le)
  refine ⟨hTimes, hmono, hz, fun n ↦ ?_, fun u hu ↦ ?_⟩
  · have := clone_kernel_support' (hz n) (hw n _)
    exact ⟨this.2.1, this.2.2⟩
  · classical
    have hex : ∃ n, u < cloneTime b d y (n + 1) := by
      obtain ⟨n, hn⟩ := (hTimes.eventually_gt_atTop u).exists
      exact ⟨n, hn.trans_le (hmono (Nat.le_succ n))⟩
    have h1 : cloneTime b d y (Nat.find hex) ≤ u := by
      rcases hk : Nat.find hex with _ | j
      · simpa [cloneTime, JumpHold.jumpTime] using hu
      · exact le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
    refine ⟨Nat.find hex, h1, Nat.find_spec hex, ?_⟩
    change JumpHold.path (cloneHold b d) (initialState 1) y u 1 = _
    rw [JumpHold.path_eq_ctmcJumpChain (cloneHold_pos b d) hE h1 (Nat.find_spec hex)]

private lemma tendsto_sub_const_atTop' (c : ℝ) : Tendsto (fun t : ℝ ↦ t - c) atTop atTop := by
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id

private lemma cnt_mono_of_iff {T : ℕ → ℝ} {cnt : ℝ → ℕ}
    (hcnt : ∀ s, 0 ≤ s → ∀ k, T k ≤ s ↔ k < cnt s) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cnt s ≤ cnt t := by
  by_contra! h
  have h1 := (hcnt s hs (cnt t)).2 h
  exact lt_irrefl _ ((hcnt t (hs.trans hst) (cnt t)).1 (h1.trans hst))

private lemma case_critical_core {T : ℕ → ℝ} {cnt : ℝ → ℕ} {δ L : ℝ} {ρ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hL : 0 < L) (hρ : Tendsto ρ atTop atTop)
    (hTm : Monotone T) (hcnt : ∀ s, 0 ≤ s → ∀ k, T k ≤ s ↔ k < cnt s)
    (hcntlim : Tendsto cnt atTop atTop)
    (hA : Tendsto (fun t ↦ (∑ k ∈ range (cnt t), exp (-(δ * T k))) / ρ t) atTop (𝓝 L))
    (hshift : ∀ c : ℝ, Tendsto (fun t ↦ ρ (t - c) / ρ t) atTop (𝓝 1))
    (y : ℕ → ℝ → ℝ) (W B : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (μB : ℝ) (μD : ℕ → ℝ)
    (hyB : ∀ k u, 0 ≤ u → |y k u / exp (δ * u)| ≤ B k) (hWB : ∀ k, |W k| ≤ B k)
    (hD : ∀ (M : ℕ) k u, (M : ℝ) ≤ u → |y k u / exp (δ * u) - W k| ≤ D M k)
    (hWc : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, W k) / n) atTop (𝓝 1))
    (hBc : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, B k) / n) atTop (𝓝 μB))
    (hDc : ∀ M, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, D M k) / n) atTop (𝓝 (μD M)))
    (hμD : Tendsto μD atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∑ k ∈ range (cnt t), y k (t - T k)) / (ρ t * exp (δ * t))) atTop
      (𝓝 L) := by
  let a : ℕ → ℝ := fun k ↦ exp (-(δ * T k))
  let A : ℕ → ℝ := fun n ↦ ∑ k ∈ range n, a k
  have ha : Antitone a := fun i j hij ↦
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hTm hij) hδ))
  have ha0 : ∀ k, 0 < a k := fun k ↦ exp_pos _
  have hAmono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
    simp only [A, sum_range_succ]
    linarith [ha0 n]
  have hAcnt : Tendsto (fun t ↦ A (cnt t)) atTop atTop := by
    refine (hρ.atTop_mul_pos hL hA).congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 0] with t ht
    field_simp
    rfl
  have hAlim : Tendsto A atTop atTop := tendsto_atTop_atTop_of_monotone hAmono fun b ↦ by
    obtain ⟨t, ht⟩ := (hAcnt.eventually_ge_atTop b).exists
    exact ⟨cnt t, ht⟩
  have hw {X : ℕ → ℝ} {μ : ℝ}
      (hX : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, X k) / n) atTop (𝓝 μ)) (c : ℝ) :
      Tendsto (fun t ↦ (∑ k ∈ range (cnt (t - c)), a k * X k) / A (cnt (t - c))) atTop
        (𝓝 μ) :=
    (tendsto_weighted_average ha hAlim hX).comp (hcntlim.comp (tendsto_sub_const_atTop' c))
  have hw0 {X : ℕ → ℝ} {μ : ℝ}
      (hX : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, X k) / n) atTop (𝓝 μ)) :
      Tendsto (fun t ↦ (∑ k ∈ range (cnt t), a k * X k) / A (cnt t)) atTop (𝓝 μ) := by
    simpa only [sub_zero] using hw hX 0
  have hR (c : ℝ) : Tendsto (fun t ↦ A (cnt (t - c)) / A (cnt t)) atTop (𝓝 1) := by
    have h1 := hA.comp (tendsto_sub_const_atTop' c)
    have h2 := (h1.mul (hshift c)).div hA hL.ne'
    rw [mul_one, div_self hL.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 0,
      (hρ.comp (tendsto_sub_const_atTop' c)).eventually_gt_atTop 0] with t ht1 ht2
    simp only [Function.comp_apply] at ht2
    simp only [Pi.div_apply, Function.comp_apply, A, a]
    field_simp
  let V : ℕ → ℝ → ℝ := fun k t ↦ y k (t - T k) / exp (δ * (t - T k))
  have hG : Tendsto (fun t ↦ (∑ k ∈ range (cnt t), a k * V k t) / A (cnt t)) atTop (𝓝 1) := by
    apply tendsto_of_forall_bounds
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hμD.eventually (eventually_lt_nhds hε))
    have hMε := hM M le_rfl
    let err : ℝ → ℝ := fun t ↦ ((∑ k ∈ range (cnt (t - M)), a k * D M k) +
        2 * ((∑ k ∈ range (cnt t), a k * B k) - ∑ k ∈ range (cnt (t - M)), a k * B k)) /
        A (cnt t)
    have herr : Tendsto err atTop (𝓝 (μD M)) := by
      have e1 := (hw (hDc M) M).mul (hR M)
      have e3 := (hw hBc M).mul (hR M)
      have h := e1.add (((hw0 hBc).sub e3).const_mul 2)
      rw [mul_one, mul_one, sub_self, mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [hAcnt.eventually_gt_atTop 0,
        (hAcnt.comp (tendsto_sub_const_atTop' M)).eventually_gt_atTop 0] with t h1 h2
      simp only [Function.comp_apply] at h2
      simp only [err]
      field_simp
    have hμD0 : 0 ≤ μD M := by
      have hnn : ∀ n : ℕ, 0 ≤ (∑ k ∈ range n, D M k) / n := fun n ↦
        div_nonneg (sum_nonneg fun k _ ↦ (abs_nonneg _).trans (hD M k M le_rfl)) n.cast_nonneg
      exact ge_of_tendsto' (hDc M) hnn
    refine ⟨fun t ↦ (∑ k ∈ range (cnt t), a k * W k) / A (cnt t) - err t,
      fun t ↦ (∑ k ∈ range (cnt t), a k * W k) / A (cnt t) + err t, 1 - μD M, 1 + μD M,
      by linarith, by linarith, (hw0 hWc).sub herr, (hw0 hWc).add herr, ?_⟩
    filter_upwards [eventually_ge_atTop (M : ℝ), hAcnt.eventually_gt_atTop 0] with t ht hApos
    have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
    have ht0 : 0 ≤ t := hM0.trans ht
    have htM : 0 ≤ t - M := by linarith
    have hle : cnt (t - M) ≤ cnt t := cnt_mono_of_iff hcnt htM (by linarith)
    have hsplit (g : ℕ → ℝ) : ∑ k ∈ range (cnt t), g k =
        ∑ k ∈ range (cnt (t - M)), g k + ∑ k ∈ Ico (cnt (t - M)) (cnt t), g k :=
      (sum_range_add_sum_Ico g hle).symm
    have hbound : |∑ k ∈ range (cnt t), a k * V k t - ∑ k ∈ range (cnt t), a k * W k| ≤
        err t * A (cnt t) := by
      simp only [err]
      rw [div_mul_cancel₀ _ hApos.ne', ← sum_sub_distrib, hsplit, hsplit (fun k ↦ a k * B k),
        add_sub_cancel_left]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hkT : T k ≤ t - M := (hcnt _ htM k).2 (mem_range.1 hk)
        rw [← mul_sub, abs_mul, abs_of_pos (ha0 k)]
        exact mul_le_mul_of_nonneg_left (hD M k _ (by linarith)) (ha0 k).le
      · rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hkT : T k ≤ t := (hcnt _ ht0 k).2 (mem_Ico.1 hk).2
        rw [← mul_sub, abs_mul, abs_of_pos (ha0 k)]
        have h1 := hyB k (t - T k) (by linarith)
        have h2 := hWB k
        have h3 : |V k t - W k| ≤ 2 * B k :=
          (abs_sub _ _).trans (by simp only [V]; linarith)
        nlinarith [ha0 k]
    rw [abs_le] at hbound
    constructor
    · rw [sub_le_iff_le_add, div_add' _ _ _ hApos.ne', div_le_div_iff_of_pos_right hApos]
      linarith [hbound.1]
    · rw [div_add' _ _ _ hApos.ne', div_le_div_iff_of_pos_right hApos]
      linarith [hbound.2]
  have h := hG.mul hA
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hAcnt.eventually_gt_atTop 0,
    hρ.eventually_gt_atTop 0] with t ht hApos hρpos
  have hterm : ∀ k ∈ range (cnt t), y k (t - T k) / exp (δ * t) = a k * V k t := by
    intro k _
    simp only [a, V]
    rw [show δ * t = δ * T k + δ * (t - T k) by ring, exp_add, exp_neg]
    field_simp
  change (∑ k ∈ range (cnt t), a k * V k t) / A (cnt t) * (A (cnt t) / ρ t) = _
  calc (∑ k ∈ range (cnt t), a k * V k t) / A (cnt t) * (A (cnt t) / ρ t)
      = (∑ k ∈ range (cnt t), a k * V k t) / ρ t := by field_simp
    _ = (∑ k ∈ range (cnt t), y k (t - T k) / exp (δ * t)) / ρ t := by
      rw [sum_congr rfl hterm]
    _ = _ := by rw [← sum_div, div_div, mul_comm]

private lemma tendsto_seedCount_atTop {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlim : Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x)) {e : ℕ → ℝ}
    (hN : Tendsto (fun u : ℝ≥0 ↦ (PoissonProcess.count gap u e : ℝ) / u) atTop (𝓝 1)) :
    Tendsto (seedCount f e) atTop atTop := by
  have h := (tendsto_norm_atTop hδ hr).atTop_mul_pos (div_pos hx hδ)
    (tendsto_seedCount_div hf hx hδ hr hlim hN)
  refine tendsto_natCast_atTop_iff.1 (h.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp

private lemma seededClones_critical {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (b d : ℝ≥0) (hbd : (b : ℝ) - d = δ) :
    ∀ᵐ ω ∂seedInputMeasure b d, ∀ (f : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ f t) →
      (∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t) →
      (∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) → ∀ x : ℝ, 0 < x →
      Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x) →
      Tendsto (fun t ↦ seededClones f b d ω t / (t ^ (r + 1) * exp (δ * t))) atTop
        (𝓝 (x / (r + 1))) := by
  have hl0 : 0 < (b : ℝ) - d := hbd ▸ hδ
  let μ := exactMeasure (cloneRates b d) 1
  obtain ⟨B, hBm, hB0, hBi, hB⟩ := cloneDiscount_envelope hl0
  obtain ⟨W, hWm, hW0, hWi, hWmean, hW⟩ := cloneDiscount_limit hl0 hBi hB
  have hp := clone_path_limit hl0 hW hB
  let term : ℕ → ℕ → Steps 1 → ℝ := fun M n y ↦
    if (M : ℝ) < cloneTime b d y (n + 1) then
      |cloneDiscount b d n y - W y| + |cloneDiscount b d (n + 1) y - W y| +
        exp (-(δ * cloneTime b d y (n + 1))) else 0
  let Dfun : ℕ → Steps 1 → ℝ := fun M y ↦ ⨆ n, min (2 * B y + 1) (term M n y)
  have hτm : ∀ n, Measurable (fun y ↦ cloneTime b d y n) := fun n ↦
    (measurable_clone_past_time b d n).mono (cloneFiltration.le n) le_rfl
  have hDm : ∀ n, Measurable (cloneDiscount b d n) := fun n ↦
    (measurable_cloneDiscount b d n).mono (cloneFiltration.le n) le_rfl
  have htm : ∀ M n, Measurable (term M n) := by
    intro M n
    refine Measurable.ite (measurableSet_lt measurable_const (hτm (n + 1))) ?_
      measurable_const
    exact ((continuous_abs.measurable.comp ((hDm n).sub hWm)).add
      (continuous_abs.measurable.comp ((hDm (n + 1)).sub hWm))).add
      ((hτm (n + 1)).const_mul δ).neg.exp
  have hDfm : ∀ M, Measurable (Dfun M) := fun M ↦ Measurable.iSup fun n ↦
    ((measurable_const.mul hBm).add measurable_const).min (htm M n)
  have ht0 : ∀ M n y, 0 ≤ term M n y := by
    intro M n y
    simp only [term]
    split_ifs <;> positivity
  have hbdd : ∀ M y, BddAbove (Set.range fun n ↦ min (2 * B y + 1) (term M n y)) :=
    fun M y ↦ ⟨2 * B y + 1, by rintro _ ⟨n, rfl⟩; exact min_le_left _ _⟩
  have hDf0 : ∀ M y, 0 ≤ Dfun M y := fun M y ↦
    le_ciSup_of_le (hbdd M y) 0 (le_min (by linarith [hB0 y]) (ht0 M 0 y))
  have hDfle : ∀ M y, Dfun M y ≤ 2 * B y + 1 := fun M y ↦ ciSup_le fun n ↦ min_le_left _ _
  have hDfi : ∀ M, Integrable (Dfun M) μ := fun M ↦
    ((hBi.const_mul 2).add (integrable_const 1)).mono' (hDfm M).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hDf0 M y)]
        exact hDfle M y)
  have hgood : ∀ᵐ y ∂μ, (∀ (M : ℕ) u, (M : ℝ) ≤ u →
      |(cellCount (cloneRates b d) 1 1 y u : ℝ) / exp (δ * u) - W y| ≤ Dfun M y) ∧
      Tendsto (fun M ↦ Dfun M y) atTop (𝓝 0) ∧ W y ≤ B y := by
    filter_upwards [ae_clone_good b d, hW, hB] with y hy hWy hBy
    obtain ⟨hτ, hτmono, hz, hstep, hpath⟩ := hy
    have hτ0 : ∀ n, 0 ≤ cloneTime b d y n := fun n ↦ by
      have h := hτmono (Nat.zero_le n)
      simpa [cloneTime, JumpHold.jumpTime] using h
    have hDn : ∀ n, cloneDiscount b d n y = exp (-(δ * cloneTime b d y n)) * cloneCount y n := by
      intro n
      simp [cloneDiscount, cloneSize, hz n, hbd, cloneTime, cloneCount]
    have hWB : W y ≤ B y := le_of_tendsto' hWy hBy
    have hD0 : ∀ n, 0 ≤ cloneDiscount b d n y := fun n ↦ cloneDiscount_nonneg b d n y
    have hdev : ∀ n, |cloneDiscount b d n y - W y| ≤ B y := fun n ↦ by
      rw [abs_le]
      constructor <;> linarith [hBy n, hD0 n, hW0 y]
    have hexp1 : ∀ n, exp (-(δ * cloneTime b d y n)) ≤ 1 := fun n ↦ by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hδ.le (hτ0 n)
    have htle : ∀ M n, term M n y ≤ 2 * B y + 1 := by
      intro M n
      simp only [term]
      split_ifs
      · linarith [hdev n, hdev (n + 1), hexp1 (n + 1)]
      · linarith [hB0 y]
    refine ⟨?_, ?_, hWB⟩
    · intro M u hMu
      have hu0 : 0 ≤ u := (M.cast_nonneg).trans hMu
      obtain ⟨k, hk1, hk2, hYk⟩ := hpath u hu0
      rw [hYk]
      have hup : (cloneCount y k : ℝ) / exp (δ * u) ≤ cloneDiscount b d k y := by
        rw [hDn, div_eq_mul_inv, ← exp_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith)) (Nat.cast_nonneg _)
      have hlow : cloneDiscount b d (k + 1) y - exp (-(δ * cloneTime b d y (k + 1))) ≤
          (cloneCount y k : ℝ) / exp (δ * u) := by
        rw [hDn, div_eq_mul_inv, ← exp_neg]
        have hs : (cloneCount y (k + 1) : ℝ) ≤ cloneCount y k + 1 := by
          exact_mod_cast (hstep k).1
        have he1 : exp (-(δ * cloneTime b d y (k + 1))) ≤ exp (-(δ * u)) :=
          exp_le_exp.2 (by nlinarith)
        nlinarith [exp_pos (-(δ * cloneTime b d y (k + 1))),
          Nat.cast_nonneg (α := ℝ) (cloneCount y k)]
      have hterm : |(cloneCount y k : ℝ) / exp (δ * u) - W y| ≤ term M k y := by
        simp only [term, ite_eq_left (show (M : ℝ) < cloneTime b d y (k + 1) by linarith)]
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (cloneDiscount b d (k + 1) y - W y),
            abs_nonneg (cloneDiscount b d k y - W y)]
        · linarith [le_abs_self (cloneDiscount b d k y - W y),
            abs_nonneg (cloneDiscount b d (k + 1) y - W y),
            exp_pos (-(δ * cloneTime b d y (k + 1)))]
      refine hterm.trans ?_
      rw [← min_eq_right (htle M k)]
      exact le_ciSup (hbdd M y) k
    · rw [Metric.tendsto_atTop]
      intro η hη
      have h2 : Tendsto (fun n ↦ exp (-(δ * cloneTime b d y n))) atTop (𝓝 0) := by
        apply tendsto_exp_atBot.comp
        simpa only [neg_mul] using hτ.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hWy.eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))).and
          (h2.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 4 by positivity))))
      refine ⟨⌈cloneTime b d y N⌉₊, fun M hM ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDf0 M y)]
      have hMN : cloneTime b d y N ≤ M :=
        (Nat.le_ceil _).trans (by exact_mod_cast hM)
      refine lt_of_le_of_lt (ciSup_le fun n ↦ ?_) (show 3 * (η / 4) < η by linarith)
      refine (min_le_right _ _).trans ?_
      simp only [term]
      split_ifs with hlt
      · have hnN : N ≤ n := by
          by_contra! h
          have := hτmono (show n + 1 ≤ N by omega)
          linarith
        have e1 := (hN n hnN).1
        have e2 := (hN (n + 1) (by omega)).1
        have e3 := (hN (n + 1) (by omega)).2
        rw [Real.dist_eq] at e1 e2
        linarith
      · positivity
  have hμD : Tendsto (fun M ↦ ∫ y, Dfun M y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := Dfun) (f := fun _ ↦ 0)
      (fun y ↦ 2 * B y + 1) (fun M ↦ (hDfm M).aestronglyMeasurable)
      ((hBi.const_mul 2).add (integrable_const 1))
      (fun M ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hDf0 M y)]
        exact hDfle M y)
      (hgood.mono fun y hy ↦ hy.2.1)
    simpa using h
  have hshift : ∀ c : ℝ, Tendsto (fun t : ℝ ↦ (t - c) ^ (r + 1) / t ^ (r + 1)) atTop (𝓝 1) := by
    intro c
    simpa using tendsto_norm_shift (δ := 0) (r := r + 1) c
  filter_upwards [ae_good_seeds b d, ae_clone_sequence hgood, ae_clone_sequence hp,
    ae_cesaro_clone hWm hWi, ae_cesaro_clone hBm hBi,
    ae_all_iff.2 fun M ↦ ae_cesaro_clone (hDfm M) (hDfi M)] with ω hs hgω hpω hWc hBc hDc
  intro f hf0 hfr hfl x hx hlim
  have hf a b ha hab := source_intervalIntegrable hfr hfl (a := a) (b := b) ha hab
  have hdiv := tendsto_cumulative_atTop hf hx hδ hr hlim
  obtain ⟨he, hS, hN⟩ := hs
  have hWc' : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, W (ω.2 k)) / n) atTop (𝓝 1) := by
    simpa only [hWmean] using hWc
  have hyB : ∀ k u, 0 ≤ u →
      |(cellCount (cloneRates b d) 1 1 (ω.2 k) u : ℝ) / exp (δ * u)| ≤ B (ω.2 k) := by
    intro k u hu
    rw [abs_of_nonneg (by positivity), ← hbd]
    exact (hpω k).2 u hu
  have hcore := case_critical_core (T := seedTime f ω.1) (cnt := seedCount f ω.1) (δ := δ)
    (L := x / (r + 1)) (ρ := fun t ↦ t ^ (r + 1)) hδ.le (by positivity)
    (tendsto_rpow_atTop (by linarith)) (monotone_seedTime hf hf0 hdiv he)
    (fun s hs k ↦ seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS hs k)
    (tendsto_seedCount_atTop hf hx hδ hr hlim hN)
    (tendsto_weight_critical hf hf0 hx hδ hr hlim he hS hN) hshift
    (fun k u ↦ (cellCount (cloneRates b d) 1 1 (ω.2 k) u : ℝ)) (fun k ↦ W (ω.2 k))
    (fun k ↦ B (ω.2 k)) (fun M k ↦ Dfun M (ω.2 k)) (∫ y, B y ∂μ) (fun M ↦ ∫ y, Dfun M y ∂μ)
    hyB (fun k ↦ by rw [abs_of_nonneg (hW0 _)]; exact (hgω k).2.2)
    (fun M k u hMu ↦ (hgω k).1 M u hMu) hWc' hBc hDc hμD
  refine hcore.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [seededClones_eq_sum hf0 he hS ht]

/-! ### Discounted reward sums along the clone jump chain -/

private noncomputable def discSum (b d : ℝ≥0) (c : ℝ) (r : CloneState → ℝ → ℝ≥0∞)
    (V : CloneState → ℝ≥0∞) : ℕ → CloneState → Steps 1 → ℝ≥0∞
  | 0, x, _ => V x
  | n + 1, x, ω => r x (ω 0).2 + ENNReal.ofReal (exp (-(c * ((ω 0).2 / cloneHold b d x)))) *
      discSum b d c r V n ((ω 0).1 x) (ctmcShift 1 ω)

private lemma measurable_discSum (b d : ℝ≥0) (c : ℝ) {r : CloneState → ℝ → ℝ≥0∞}
    (hr : ∀ x, Measurable (r x)) (V : CloneState → ℝ≥0∞) (n : ℕ) :
    ∀ x, Measurable (discSum b d c r V n x) := by
  induction n with
  | zero => intro x; exact measurable_const
  | succ n ih =>
    intro x
    have hg : Measurable fun z : CloneState × Steps 1 ↦ discSum b d c r V n z.1 z.2 :=
      measurable_from_prod_countable_right fun y ↦ ih y
    have hsh : Measurable (ctmcShift (ι := CloneState) 1) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (1 + j)
    have hE : Measurable fun ω : Steps 1 ↦ (ω 0).2 := (measurable_pi_apply 0).snd
    have hx : Measurable fun ω : Steps 1 ↦ (ω 0).1 x :=
      (measurable_pi_apply x).comp (measurable_pi_apply 0).fst
    change Measurable fun ω : Steps 1 ↦ r x (ω 0).2 +
      ENNReal.ofReal (exp (-(c * ((ω 0).2 / cloneHold b d x)))) *
        discSum b d c r V n ((ω 0).1 x) (ctmcShift 1 ω)
    exact ((hr x).comp hE).add ((ENNReal.measurable_ofReal.comp
      ((hE.div_const _).const_mul c).neg.exp).mul (hg.comp (hx.prodMk hsh)))

private lemma lintegral_discSum_succ (b d : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {r : CloneState → ℝ → ℝ≥0∞} (hr : ∀ x, Measurable (r x)) (V : CloneState → ℝ≥0∞)
    (n : ℕ) (x : CloneState) :
    ∫⁻ ω, discSum b d c r V (n + 1) x ω ∂exactMeasure (cloneRates b d) 1 =
      ∫⁻ e, r x e ∂expMeasure 1 + ENNReal.ofReal (cloneHold b d x / (cloneHold b d x + c)) *
        ∫⁻ y, (∫⁻ ω, discSum b d c r V n y ω ∂exactMeasure (cloneRates b d) 1)
          ∂(cloneKernel b d x).toMeasure := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let P := cloneKernel b d
  let g : ℝ → ℝ≥0∞ := fun e ↦ ENNReal.ofReal (exp (-(c * (e / cloneHold b d x))))
  let F : ((CloneState → CloneState) × ℝ) × Steps 1 → ℝ≥0∞ := fun p ↦
    r x p.1.2 + g p.1.2 * discSum b d c r V n (p.1.1 x) p.2
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_id.div_const _).const_mul c).neg.exp
  have hD : Measurable fun p : CloneState × Steps 1 ↦ discSum b d c r V n p.1 p.2 :=
    measurable_from_prod_countable_right fun y ↦ measurable_discSum b d c hr V n y
  have hx : Measurable fun p : ((CloneState → CloneState) × ℝ) × Steps 1 ↦ p.1.1 x :=
    (measurable_pi_apply x).comp measurable_fst.fst
  have hFm : Measurable F := ((hr x).comp measurable_fst.snd).add
    ((hgm.comp measurable_fst.snd).mul (hD.comp (hx.prodMk measurable_snd)))
  have hmap : Measurable fun ω : Steps 1 ↦ (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply (1 + j))
  have heq : ∫⁻ ω, discSum b d c r V (n + 1) x ω ∂exactMeasure (cloneRates b d) 1 =
      ∫⁻ p, F p ∂(JumpHold.stepMeasure P).prod (JumpHold.inputMeasure P) := by
    change ∫⁻ ω, discSum b d c r V (n + 1) x ω ∂JumpHold.inputMeasure P = _
    rw [← JumpHold.inputMeasure_map_first, lintegral_map hFm hmap]
    rfl
  rw [heq, lintegral_prod _ hFm.aemeasurable]
  let Φ : CloneState → ℝ≥0∞ := fun y ↦ ∫⁻ ω', discSum b d c r V n y ω' ∂JumpHold.inputMeasure P
  have hinner : ∀ a : (CloneState → CloneState) × ℝ,
      ∫⁻ ω', F (a, ω') ∂JumpHold.inputMeasure P = r x a.2 + g a.2 * Φ (a.1 x) := by
    intro a
    simp only [F]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_discSum b d c hr V n _)]
  rw [lintegral_congr hinner, lintegral_add_left
    (f := fun a : (CloneState → CloneState) × ℝ ↦ r x a.2) ((hr x).comp measurable_snd)]
  congr 1
  · rw [← lintegral_map (hr x) measurable_snd, JumpHold.stepMeasure_map_snd]
  · calc ∫⁻ a, g a.2 * Φ (a.1 x) ∂JumpHold.stepMeasure P
        = ∫⁻ a, Φ (a.1 x) * g a.2
            ∂(Measure.infinitePi fun y ↦ (P y).toMeasure).prod (expMeasure 1) := by
          simp_rw [mul_comm]
          rfl
      _ = (∫⁻ f, Φ (f x) ∂Measure.infinitePi fun y ↦ (P y).toMeasure) *
            ∫⁻ e, g e ∂expMeasure 1 :=
          lintegral_prod_mul (f := fun f : CloneState → CloneState ↦ Φ (f x))
            ((measurable_of_countable Φ).comp
              (measurable_pi_apply x : Measurable fun f : CloneState → CloneState ↦ f x)
              ).aemeasurable hgm.aemeasurable
      _ = _ := by
          rw [mul_comm]
          congr 1
          · have hq := cloneHold_pos b d x
            have h := JumpHold.lintegral_exp_neg_mul_expMeasure_one (div_nonneg hc hq.le)
            have hg' : g = fun e ↦ ENNReal.ofReal (exp (-(c / cloneHold b d x * e))) := by
              funext e
              simp only [g]
              ring_nf
            rw [hg', h]
            congr 1
            field_simp
          · rw [← Measure.infinitePi_map_eval (fun y ↦ (P y).toMeasure) x]
            exact (lintegral_map (measurable_of_countable Φ)
              (measurable_pi_apply x : Measurable fun f : CloneState → CloneState ↦ f x)).symm

private lemma discSum_eq (b d : ℝ≥0) (c : ℝ) (r : CloneState → ℝ → ℝ≥0∞)
    (V : CloneState → ℝ≥0∞) (n : ℕ) : ∀ (x : CloneState) (ω : Steps 1),
    discSum b d c r V n x ω =
      (∑ k ∈ range n, ENNReal.ofReal (exp (-(c * JumpHold.jumpTime (cloneHold b d) x ω k))) *
        r (ctmcJumpChain x ω k) (ω k).2) +
      ENNReal.ofReal (exp (-(c * JumpHold.jumpTime (cloneHold b d) x ω n))) *
        V (ctmcJumpChain x ω n) := by
  induction n with
  | zero =>
    intro x ω
    simp [discSum, JumpHold.jumpTime, ctmcJumpChain]
  | succ n ih =>
    intro x ω
    have hT (k : ℕ) : ENNReal.ofReal (exp (-(c * JumpHold.jumpTime (cloneHold b d) x ω (k + 1)))) =
        ENNReal.ofReal (exp (-(c * ((ω 0).2 / cloneHold b d x)))) *
          ENNReal.ofReal (exp (-(c * JumpHold.jumpTime (cloneHold b d) ((ω 0).1 x)
            (ctmcShift 1 ω) k))) := by
      rw [JumpHold.jumpTime_succ_eq, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      ring_nf
    have hX (k : ℕ) : ctmcJumpChain x ω (k + 1) = ctmcJumpChain ((ω 0).1 x) (ctmcShift 1 ω) k :=
      JumpHold.ctmcJumpChain_succ_eq x ω k
    have hE (k : ℕ) : (ω (k + 1)).2 = (ctmcShift 1 ω k).2 := by
      simp only [ctmcShift, Nat.add_comm 1 k]
    rw [discSum, ih, sum_range_succ', hT, hX]
    simp only [hT, hX, hE]
    simp only [JumpHold.jumpTime, range_zero, sum_empty, mul_zero, neg_zero, exp_zero,
      ENNReal.ofReal_one, one_mul, ctmcJumpChain]
    rw [mul_add, mul_sum]
    simp only [mul_assoc]
    ring

private lemma ae_expMeasure_nonneg : ∀ᵐ e ∂expMeasure 1, 0 ≤ e := by
  have h0 : expMeasure 1 (Set.Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    refine (setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ gammaPDF_of_neg hx).trans ?_
    simp
  rw [ae_iff]
  have hset : {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 := by
    ext e
    simp
  rw [hset, h0]

private lemma clone_sum_rate_succ {b d : ℝ≥0} (V : CloneState → ℝ≥0) (z : CloneState)
    (h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z ≠ 0) :
    ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) =
      cloneHold b d z * V z +
        ∑ e, eventRate (cloneRates b d) 1 e z * ((V (eventSucc 1 e z) : ℝ) - V z) := by
  have hq : cloneHold b d z = ∑ e, eventRate (cloneRates b d) 1 e z :=
    EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h
  rw [hq, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun e _ ↦ by ring

private lemma clone_step_le {b d : ℝ≥0} {c : ℝ} (hc : 0 < c) (V : CloneState → ℝ≥0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (z : CloneState)
    (h0 : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0 →
      ρ * (1 + c) + V z ≤ (1 + c) * V z)
    (h1 : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z ≠ 0 →
      ρ * (cloneHold b d z + c) +
        ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) ≤
          (cloneHold b d z + c) * V z) :
    ENNReal.ofReal ρ + ENNReal.ofReal (cloneHold b d z / (cloneHold b d z + c)) *
      ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure ≤ V z := by
  have hq := cloneHold_pos b d z
  have hqc : 0 < cloneHold b d z + c := by linarith
  have hV : (0 : ℝ) ≤ V z := (V z).2
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · have hP : cloneKernel b d z = PMF.pure z :=
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h
    have hq1 : cloneHold b d z = 1 := by simp [cloneHold, EventJumpHold.holdRate, h]
    rw [hP, PMF.toMeasure_pure, lintegral_dirac, hq1, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hρ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1c : 0 < 1 + c := by linarith
    have := h0 h
    rw [show ρ + 1 / (1 + c) * (V z : ℝ) = (ρ * (1 + c) + V z) / (1 + c) by field_simp,
      div_le_iff₀ h1c]
    linarith
  · have hw := clone_jump_weighted z h V
    have hsum0 : 0 ≤ ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) :=
      sum_nonneg fun e _ ↦ mul_nonneg (eventRate_nonneg _ _ _ _) (V _).2
    have hsplit : ENNReal.ofReal (cloneHold b d z / (cloneHold b d z + c)) *
        ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure =
        ENNReal.ofReal (1 / (cloneHold b d z + c)) * (ENNReal.ofReal (cloneHold b d z) *
          ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [hsplit, hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hρ (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have := h1 h
    rw [show ρ + 1 / (cloneHold b d z + c) *
        ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) =
        (ρ * (cloneHold b d z + c) +
          ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ)) /
          (cloneHold b d z + c) by field_simp, div_le_iff₀ hqc]
    linarith

private lemma clone_step_eq {b d : ℝ≥0} {c : ℝ} (hc : 0 < c) (V : CloneState → ℝ≥0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (z : CloneState)
    (h0 : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0 →
      ρ * (1 + c) + V z = (1 + c) * V z)
    (h1 : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z ≠ 0 →
      ρ * (cloneHold b d z + c) +
        ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) =
          (cloneHold b d z + c) * V z) :
    ENNReal.ofReal ρ + ENNReal.ofReal (cloneHold b d z / (cloneHold b d z + c)) *
      ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure = V z := by
  have hq := cloneHold_pos b d z
  have hqc : 0 < cloneHold b d z + c := by linarith
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · have hP : cloneKernel b d z = PMF.pure z :=
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h
    have hq1 : cloneHold b d z = 1 := by simp [cloneHold, EventJumpHold.holdRate, h]
    rw [hP, PMF.toMeasure_pure, lintegral_dirac, hq1, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hρ (by positivity)]
    congr 1
    have h1c : 0 < 1 + c := by linarith
    have := h0 h
    field_simp
    linarith
  · have hw := clone_jump_weighted z h V
    have hsum0 : 0 ≤ ∑ e, eventRate (cloneRates b d) 1 e z * (V (eventSucc 1 e z) : ℝ) :=
      sum_nonneg fun e _ ↦ mul_nonneg (eventRate_nonneg _ _ _ _) (V _).2
    have hsplit : ENNReal.ofReal (cloneHold b d z / (cloneHold b d z + c)) *
        ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure =
        ENNReal.ofReal (1 / (cloneHold b d z + c)) * (ENNReal.ofReal (cloneHold b d z) *
          ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d z).toMeasure) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [hsplit, hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hρ (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    have := h1 h
    field_simp
    linarith

private lemma lintegral_discSum_le (b d : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {r : CloneState → ℝ → ℝ≥0∞} (hr : ∀ x, Measurable (r x)) (V : CloneState → ℝ≥0∞)
    (hstep : ∀ x, ∫⁻ e, r x e ∂expMeasure 1 +
      ENNReal.ofReal (cloneHold b d x / (cloneHold b d x + c)) *
        ∫⁻ y, V y ∂(cloneKernel b d x).toMeasure ≤ V x) (n : ℕ) :
    ∀ x, ∫⁻ ω, discSum b d c r V n x ω ∂exactMeasure (cloneRates b d) 1 ≤ V x := by
  induction n with
  | zero => intro x; simp [discSum]
  | succ n ih =>
    intro x
    rw [lintegral_discSum_succ b d hc hr V n x]
    refine le_trans ?_ (hstep x)
    gcongr with y
    exact ih y

private lemma lintegral_discSum_eq (b d : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {r : CloneState → ℝ → ℝ≥0∞} (hr : ∀ x, Measurable (r x)) (V : CloneState → ℝ≥0∞)
    (hstep : ∀ x, ∫⁻ e, r x e ∂expMeasure 1 +
      ENNReal.ofReal (cloneHold b d x / (cloneHold b d x + c)) *
        ∫⁻ y, V y ∂(cloneKernel b d x).toMeasure = V x) (n : ℕ) :
    ∀ x, ∫⁻ ω, discSum b d c r V n x ω ∂exactMeasure (cloneRates b d) 1 = V x := by
  induction n with
  | zero => intro x; simp [discSum]
  | succ n ih =>
    intro x
    rw [lintegral_discSum_succ b d hc hr V n x, lintegral_congr ih]
    exact hstep x

private lemma clone_lintegral_xi_lt_top (b d : ℝ≥0) {c : ℝ} (hc : 0 < c)
    (hcl : (b : ℝ) - d < c) :
    ∫⁻ y, ∑' n, ENNReal.ofReal (exp (-(c * cloneTime b d y n)))
      ∂exactMeasure (cloneRates b d) 1 < ⊤ := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let a : ℝ≥0 := (((b : ℝ) + d) / (c - ((b : ℝ) - d))).toNNReal
  let c₀ : ℝ≥0 := (1 + 1 / c).toNNReal
  let V : CloneState → ℝ≥0 := fun z ↦ cloneSizePolynomial 0 a z + c₀
  have hcl' : 0 < c - ((b : ℝ) - d) := by linarith
  have ha : (a : ℝ) = ((b : ℝ) + d) / (c - ((b : ℝ) - d)) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hcl'.le)
  have hc₀ : (c₀ : ℝ) = 1 + 1 / c := Real.coe_toNNReal _ (by positivity)
  have hVz : ∀ z, (V z : ℝ) = a * cloneSize z + (1 + 1 / c) := by
    intro z
    simp [V, cloneSizePolynomial, hc₀]
  have hstep : ∀ x, ∫⁻ _, (1 : ℝ≥0∞) ∂expMeasure 1 +
      ENNReal.ofReal (cloneHold b d x / (cloneHold b d x + c)) *
        ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d x).toMeasure ≤ V x := by
    intro z
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    apply clone_step_le hc V zero_le_one z
    · intro _
      have hs : (0 : ℝ) ≤ cloneSize z := (cloneSize z).2
      rw [hVz]
      have : 0 ≤ (a : ℝ) * cloneSize z := by positivity
      have hcc : c * (1 / c) = 1 := by field_simp
      nlinarith
    · intro h1
      rw [clone_sum_rate_succ V z h1]
      have hgen := clone_generator_size_polynomial 0 a b d z
      have hgen' : ∑ e, eventRate (cloneRates b d) 1 e z *
          ((V (eventSucc 1 e z) : ℝ) - V z) = a * ((b : ℝ) - d) * cloneSize z := by
        rw [← hgen.trans (by push_cast; ring : _ = (a : ℝ) * ((b : ℝ) - d) * cloneSize z)]
        refine sum_congr rfl fun e _ ↦ ?_
        congr 1
        simp only [V, NNReal.coe_add]
        ring
      have hq : cloneHold b d z = ((b : ℝ) + d) * cloneSize z := by
        change EventJumpHold.holdRate (eventRate (cloneRates b d) 1) z = _
        rw [EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h1, cloneRate_sum]
        simp [cloneSize]
      rw [hgen', hq, hVz]
      have hab : (a : ℝ) * (c - ((b : ℝ) - d)) = (b : ℝ) + d := by
        rw [ha]
        field_simp
      have hcc : c * (1 / c) = 1 := by field_simp
      have hs : (0 : ℝ) ≤ cloneSize z := (cloneSize z).2
      nlinarith
  have hle := lintegral_discSum_le b d hc.le (r := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun z ↦ (V z : ℝ≥0∞)) hstep
  have hτm : ∀ n, Measurable (fun y ↦ cloneTime b d y n) := fun n ↦
    (measurable_clone_past_time b d n).mono (cloneFiltration.le n) le_rfl
  have hm : ∀ n, Measurable fun y ↦ ENNReal.ofReal (exp (-(c * cloneTime b d y n))) :=
    fun n ↦ ENNReal.measurable_ofReal.comp ((hτm n).const_mul c).neg.exp
  rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
  refine lt_of_le_of_lt (ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_)
    (ENNReal.coe_lt_top (r := V (initialState 1)))
  rw [← lintegral_finsetSum _ fun n _ ↦ hm n]
  refine le_trans (lintegral_mono fun y ↦ ?_) (hle N (initialState 1))
  rw [discSum_eq]
  simp only [mul_one]
  exact le_self_add

private lemma exp_mul_count_le {τ : ℕ → ℝ} (hτ : Monotone τ) {c : ℝ} (hc : 0 ≤ c) {u : ℝ}
    {k : ℕ} (hk : τ k ≤ u) :
    exp (-(c * u)) * k ≤ ∑ n ∈ range k, exp (-(c * τ (n + 1))) := by
  have h : exp (-(c * u)) * k = ∑ _n ∈ range k, exp (-(c * u)) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [h]
  refine sum_le_sum fun n hn ↦ exp_le_exp.2 (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_left ((hτ (mem_range.1 hn)).trans hk) hc

private lemma sum_range_ofReal_le_tsum {τ : ℕ → ℝ} (c : ℝ) (k : ℕ) :
    ENNReal.ofReal (∑ n ∈ range k, exp (-(c * τ (n + 1)))) ≤
      ∑' n, ENNReal.ofReal (exp (-(c * τ n))) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ (exp_pos _).le]
  refine le_trans ?_ (sum_le_tsum (range (k + 1)))
  rw [sum_range_succ']
  exact le_self_add

private lemma count_le_succ {s : ℕ → ℕ} (h0 : s 0 = 1) (hs : ∀ n, s (n + 1) ≤ s n + 1)
    (n : ℕ) : (s n : ℝ) ≤ 1 + n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have := hs n
    push_cast
    have : (s (n + 1) : ℝ) ≤ s n + 1 := by exact_mod_cast this
    linarith

private lemma clone_lintegral_phi {b d : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hl : (b : ℝ) - d < δ) :
    ∫⁻ y, ∑' n, ENNReal.ofReal ((cloneSize (ctmcJumpChain (initialState 1) y n) : ℝ) *
      (exp (-(δ * cloneTime b d y n)) - exp (-(δ * cloneTime b d y (n + 1)))))
      ∂exactMeasure (cloneRates b d) 1 = ENNReal.ofReal (δ / (δ - ((b : ℝ) - d))) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set l := (b : ℝ) - d with hl_def
  have hδl : 0 < δ - l := by linarith
  let μ := exactMeasure (cloneRates b d) 1
  let j : ℝ≥0 := (δ / (δ - l)).toNNReal
  have hj : (j : ℝ) = δ / (δ - l) := Real.coe_toNNReal _ (by positivity)
  let V : CloneState → ℝ≥0 := fun z ↦ cloneSizePolynomial 0 j z
  have hVz : ∀ z, (V z : ℝ) = δ / (δ - l) * cloneSize z := by
    intro z
    simp [V, cloneSizePolynomial, hj]
  let r : CloneState → ℝ → ℝ≥0∞ := fun x e ↦
    ENNReal.ofReal ((cloneSize x : ℝ) * (1 - exp (-(δ * (e / cloneHold b d x)))))
  have hr : ∀ x, Measurable (r x) := fun x ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_const.sub
      (((measurable_id.div_const _).const_mul δ).neg.exp)))
  have hrint : ∀ x, ∫⁻ e, r x e ∂expMeasure 1 =
      ENNReal.ofReal ((cloneSize x : ℝ) * δ / (cloneHold b d x + δ)) := by
    intro x
    have hq := cloneHold_pos b d x
    have hs : (0 : ℝ) ≤ cloneSize x := (cloneSize x).2
    let g : ℝ → ℝ≥0∞ := fun e ↦
      ENNReal.ofReal (cloneSize x) * ENNReal.ofReal (exp (-(δ / cloneHold b d x * e)))
    have hsum : ∀ᵐ e ∂expMeasure 1, r x e + g e = ENNReal.ofReal (cloneSize x) := by
      filter_upwards [ae_expMeasure_nonneg] with e he
      have h1 : exp (-(δ * (e / cloneHold b d x))) ≤ 1 := by
        rw [exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hδ.le (div_nonneg he hq.le)
      simp only [r, g]
      rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add (mul_nonneg hs (by linarith))
        (by positivity)]
      congr 1
      rw [show δ / cloneHold b d x * e = δ * (e / cloneHold b d x) by ring]
      ring
    have hg : ∫⁻ e, g e ∂expMeasure 1 =
        ENNReal.ofReal ((cloneSize x : ℝ) * (cloneHold b d x / (cloneHold b d x + δ))) := by
      simp only [g]
      rw [lintegral_const_mul _ (by fun_prop),
        JumpHold.lintegral_exp_neg_mul_expMeasure_one (div_nonneg hδ.le hq.le),
        ← ENNReal.ofReal_mul hs]
      congr 2
      field_simp
    have htot : ∫⁻ e, r x e ∂expMeasure 1 + ∫⁻ e, g e ∂expMeasure 1 =
        ENNReal.ofReal (cloneSize x) := by
      rw [← lintegral_add_left (hr x), lintegral_congr_ae hsum, lintegral_const, measure_univ,
        mul_one]
    rw [hg] at htot
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top htot,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    field_simp
    ring
  have hstep : ∀ x, ∫⁻ e, r x e ∂expMeasure 1 +
      ENNReal.ofReal (cloneHold b d x / (cloneHold b d x + δ)) *
        ∫⁻ y, (V y : ℝ≥0∞) ∂(cloneKernel b d x).toMeasure = V x := by
    intro z
    have hs : (0 : ℝ) ≤ cloneSize z := (cloneSize z).2
    have hq := cloneHold_pos b d z
    rw [hrint]
    apply clone_step_eq hδ V (by positivity) z
    · intro h0
      have hq1 : cloneHold b d z = 1 := by simp [cloneHold, EventJumpHold.holdRate, h0]
      have htr := cloneRate_sum b d z
      rw [h0] at htr
      have hsz : ((z 0 : ℝ) + z 1) = cloneSize z := by simp [cloneSize]
      rw [hsz] at htr
      have hls : l * cloneSize z = 0 := by
        have hb := b.2
        have hd := d.2
        have h1 : ((b : ℝ) + d) * cloneSize z = 0 := htr.symm
        have h2 : 0 ≤ (b : ℝ) * cloneSize z := mul_nonneg hb hs
        have h3 : 0 ≤ (d : ℝ) * cloneSize z := mul_nonneg hd hs
        have h4 : (b : ℝ) * cloneSize z = 0 := by nlinarith
        have h5 : (d : ℝ) * cloneSize z = 0 := by nlinarith
        rw [hl_def, sub_mul, h4, h5, sub_zero]
      rw [hq1, hVz]
      field_simp
      nlinarith
    · intro h1
      rw [clone_sum_rate_succ V z h1]
      have hgen := clone_generator_size_polynomial 0 j b d z
      have hgen' : ∑ e, eventRate (cloneRates b d) 1 e z *
          ((V (eventSucc 1 e z) : ℝ) - V z) = δ / (δ - l) * l * cloneSize z := by
        rw [← hgen.trans (by push_cast; rw [hj]; ring : _ = δ / (δ - l) * l * cloneSize z)]
      rw [hgen', hVz]
      field_simp
      ring
  have hE := lintegral_discSum_eq b d hδ.le hr (fun z ↦ (V z : ℝ≥0∞)) hstep
  let φ : ℕ → Steps 1 → ℝ≥0∞ := fun n y ↦
    ENNReal.ofReal ((cloneSize (ctmcJumpChain (initialState 1) y n) : ℝ) *
      (exp (-(δ * cloneTime b d y n)) - exp (-(δ * cloneTime b d y (n + 1)))))
  let rem : ℕ → Steps 1 → ℝ≥0∞ := fun N y ↦
    ENNReal.ofReal (exp (-(δ * cloneTime b d y N))) * V (ctmcJumpChain (initialState 1) y N)
  have hτm : ∀ n, Measurable (fun y ↦ cloneTime b d y n) := fun n ↦
    (measurable_clone_past_time b d n).mono (cloneFiltration.le n) le_rfl
  have hXm : ∀ n, Measurable (fun y : Steps 1 ↦ ctmcJumpChain (initialState 1) y n) := fun n ↦
    (measurable_clone_past_state n).mono (cloneFiltration.le n) le_rfl
  have hφm : ∀ n, Measurable (φ n) := fun n ↦ ENNReal.measurable_ofReal.comp
    (((measurable_of_countable (fun z : CloneState ↦ (cloneSize z : ℝ))).comp (hXm n)).mul
      (((hτm n).const_mul δ).neg.exp.sub ((hτm (n + 1)).const_mul δ).neg.exp))
  have hremm : ∀ N, Measurable (rem N) := fun N ↦
    (ENNReal.measurable_ofReal.comp ((hτm N).const_mul δ).neg.exp).mul
      ((measurable_of_countable (fun z : CloneState ↦ (V z : ℝ≥0∞))).comp (hXm N))
  have hdisc : ∀ N y, discSum b d δ r (fun z ↦ (V z : ℝ≥0∞)) N (initialState 1) y =
      ∑ n ∈ range N, φ n y + rem N y := by
    intro N y
    rw [discSum_eq]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [r, φ]
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    have hT : cloneTime b d y (n + 1) = cloneTime b d y n +
        (y n).2 / cloneHold b d (ctmcJumpChain (initialState 1) y n) := by
      simp only [cloneTime, JumpHold.jumpTime, JumpHold.holdingTime, sum_range_succ]
    rw [hT, show -(δ * (cloneTime b d y n +
        (y n).2 / cloneHold b d (ctmcJumpChain (initialState 1) y n))) =
        -(δ * cloneTime b d y n) +
          -(δ * ((y n).2 / cloneHold b d (ctmcJumpChain (initialState 1) y n))) by ring,
      exp_add]
    ring
  have hsumE : ∀ N, ∑ n ∈ range N, ∫⁻ y, φ n y ∂μ + ∫⁻ y, rem N y ∂μ = j := by
    intro N
    have h := hE N (initialState 1)
    have hV0 : (V (initialState 1) : ℝ≥0∞) = j := by
      simp [V, cloneSizePolynomial, cloneSize, initialState]
    rw [hV0, lintegral_congr (hdisc N), lintegral_add_right _ (hremm N),
      lintegral_finsetSum _ fun n _ ↦ hφm n] at h
    exact h
  -- the remainder vanishes
  let ε : ℝ := (max l 0 + δ) / 2
  have hε0 : 0 < ε := by have := le_max_right l 0; simp only [ε]; linarith
  have hεl : l < ε := by have := le_max_left l 0; simp only [ε]; linarith
  have hεδ : ε < δ := by
    have : max l 0 < δ := max_lt hl hδ
    simp only [ε]
    linarith
  have hXiδ := clone_lintegral_xi_lt_top b d hδ hl
  have hXiε := clone_lintegral_xi_lt_top b d hε0 hεl
  have hXiδm : Measurable fun y ↦ ∑' n, ENNReal.ofReal (exp (-(δ * cloneTime b d y n))) :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp ((hτm n).const_mul δ).neg.exp
  have hXiεm : Measurable fun y ↦ ∑' n, ENNReal.ofReal (exp (-(ε * cloneTime b d y n))) :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp ((hτm n).const_mul ε).neg.exp
  have hrem0 : Tendsto (fun N ↦ ∫⁻ y, rem N y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0)
      (fun y ↦ ENNReal.ofReal j * (1 + ∑' n, ENNReal.ofReal (exp (-(δ * cloneTime b d y n)))))
      hremm ?_ ?_ ?_
    · simpa using h
    · intro N
      filter_upwards [ae_clone_good b d] with y hy
      obtain ⟨_, hτmono, hz, hstep', _⟩ := hy
      have hsN := count_le_succ (s := cloneCount y) rfl (fun n ↦ (hstep' n).1) N
      have hsz : (cloneSize (ctmcJumpChain (initialState 1) y N) : ℝ) = cloneCount y N := by
        simp [cloneSize, hz N, cloneCount]
      have hcnt := exp_mul_count_le hτmono hδ.le (le_refl (cloneTime b d y N))
      have hle1 := sum_range_ofReal_le_tsum (τ := cloneTime b d y) δ N
      simp only [rem]
      rw [← ENNReal.ofReal_coe_nnreal, hVz, ← ENNReal.ofReal_mul (exp_pos _).le, hsz]
      calc ENNReal.ofReal (exp (-(δ * cloneTime b d y N)) * (δ / (δ - l) * cloneCount y N))
          ≤ ENNReal.ofReal (δ / (δ - l) * (1 + ∑ n ∈ range N,
              exp (-(δ * cloneTime b d y (n + 1))))) := by
            apply ENNReal.ofReal_le_ofReal
            have he1 : exp (-(δ * cloneTime b d y N)) ≤ 1 := by
              rw [exp_le_one_iff, neg_nonpos]
              have h0 : cloneTime b d y 0 ≤ cloneTime b d y N := hτmono (Nat.zero_le N)
              have : cloneTime b d y 0 = 0 := by simp [cloneTime, JumpHold.jumpTime]
              nlinarith
            have hj0 : 0 ≤ δ / (δ - l) := by positivity
            have hexp := exp_pos (-(δ * cloneTime b d y N))
            have h1 : exp (-(δ * cloneTime b d y N)) * cloneCount y N ≤
                exp (-(δ * cloneTime b d y N)) * (1 + N) :=
              mul_le_mul_of_nonneg_left hsN hexp.le
            have h2 : exp (-(δ * cloneTime b d y N)) * (1 + N) ≤
                1 + ∑ n ∈ range N, exp (-(δ * cloneTime b d y (n + 1))) := by
              have : exp (-(δ * cloneTime b d y N)) * (1 + N) =
                  exp (-(δ * cloneTime b d y N)) + exp (-(δ * cloneTime b d y N)) * N := by
                ring
              linarith
            calc exp (-(δ * cloneTime b d y N)) * (δ / (δ - l) * cloneCount y N)
                = δ / (δ - l) * (exp (-(δ * cloneTime b d y N)) * cloneCount y N) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) hj0
        _ ≤ ENNReal.ofReal j * (1 + ∑' n, ENNReal.ofReal (exp (-(δ * cloneTime b d y n)))) := by
            rw [ENNReal.ofReal_mul (by positivity), ← hj, ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_add zero_le_one (sum_nonneg fun _ _ ↦ (exp_pos _).le),
              ENNReal.ofReal_one]
            gcongr
    · rw [lintegral_const_mul (ENNReal.ofReal j)
        (f := fun y ↦ 1 + ∑' n, ENNReal.ofReal (exp (-(δ * cloneTime b d y n))))
        (measurable_const.add hXiδm),
        lintegral_add_left (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const, lintegral_const,
        measure_univ, mul_one]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hXiδ.ne⟩)
    · filter_upwards [ae_clone_good b d, ae_lt_top hXiεm hXiε.ne] with y hy hfin
      obtain ⟨hτ, hτmono, hz, hstep', _⟩ := hy
      have hsz : ∀ N, (cloneSize (ctmcJumpChain (initialState 1) y N) : ℝ) = cloneCount y N := by
        intro N
        simp [cloneSize, hz N, cloneCount]
      set X := (∑' n, ENNReal.ofReal (exp (-(ε * cloneTime b d y n)))).toReal
      have hbound : ∀ N, exp (-(δ * cloneTime b d y N)) * cloneCount y N ≤
          exp (-((δ - ε) * cloneTime b d y N)) * (1 + X) := by
        intro N
        have hsN := count_le_succ (s := cloneCount y) rfl (fun n ↦ (hstep' n).1) N
        have hcnt := exp_mul_count_le hτmono hε0.le (le_refl (cloneTime b d y N))
        have hle1 := sum_range_ofReal_le_tsum (τ := cloneTime b d y) ε N
        have hX : ∑ n ∈ range N, exp (-(ε * cloneTime b d y (n + 1))) ≤ X := by
          rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne]
          exact hle1
        have he1 : exp (-(ε * cloneTime b d y N)) ≤ 1 := by
          rw [exp_le_one_iff, neg_nonpos]
          have h0 : cloneTime b d y 0 ≤ cloneTime b d y N := hτmono (Nat.zero_le N)
          have : cloneTime b d y 0 = 0 := by simp [cloneTime, JumpHold.jumpTime]
          nlinarith
        have hsplit : exp (-(δ * cloneTime b d y N)) =
            exp (-((δ - ε) * cloneTime b d y N)) * exp (-(ε * cloneTime b d y N)) := by
          rw [← exp_add]
          ring_nf
        rw [hsplit, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        nlinarith [exp_pos (-(ε * cloneTime b d y N))]
      have hlim : Tendsto (fun N ↦ exp (-((δ - ε) * cloneTime b d y N)) * (1 + X)) atTop
          (𝓝 0) := by
        have hneg : Tendsto (fun N ↦ -((δ - ε) * cloneTime b d y N)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hτ.const_mul_atTop (sub_pos.2 hεδ))
        have h := (tendsto_exp_atBot.comp hneg).mul_const (1 + X)
        simpa using h
      have hlim' : Tendsto (fun N ↦ exp (-(δ * cloneTime b d y N)) * cloneCount y N) atTop
          (𝓝 0) :=
        squeeze_zero (fun N ↦ by positivity) hbound hlim
      have h := ENNReal.tendsto_ofReal (hlim'.const_mul (δ / (δ - l)))
      rw [mul_zero, ENNReal.ofReal_zero] at h
      refine h.congr fun N ↦ ?_
      simp only [rem]
      rw [← ENNReal.ofReal_coe_nnreal, hVz, ← ENNReal.ofReal_mul (exp_pos _).le, hsz]
      ring_nf
  -- conclude
  rw [lintegral_tsum fun n ↦ (hφm n).aemeasurable]
  have hpart : Tendsto (fun N ↦ ∑ n ∈ range N, ∫⁻ y, φ n y ∂μ) atTop (𝓝 (j : ℝ≥0∞)) := by
    have hrem' : Tendsto (fun N ↦ (j : ℝ≥0∞) - ∫⁻ y, rem N y ∂μ) atTop (𝓝 ((j : ℝ≥0∞) - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hrem0 (Or.inl ENNReal.coe_ne_top)
    rw [tsub_zero] at hrem'
    refine hrem'.congr fun N ↦ ?_
    have h := hsumE N
    have hfin : ∫⁻ y, rem N y ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := j)) ?_
      rw [← h]
      exact le_add_self
    exact (ENNReal.eq_sub_of_add_eq hfin h).symm
  rw [tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) hpart, ← hj, ENNReal.ofReal_coe_nnreal]

/-! ### Clone functionals for the subcritical case -/

private noncomputable def cloneAt (b d : ℝ≥0) (a : ℝ) (y : Steps 1) : ℝ :=
  (∑' n, if cloneTime b d y n ≤ a ∧ a < cloneTime b d y (n + 1) then
    ((cloneCount y n : ℝ≥0∞)) else 0).toReal

private noncomputable def cloneJumps (b d : ℝ≥0) (α β : ℝ) (y : Steps 1) : ℝ≥0∞ :=
  ∑' n, if α < cloneTime b d y (n + 1) ∧ cloneTime b d y (n + 1) ≤ β then 1 else 0

private noncomputable def cloneXi (b d : ℝ≥0) (c : ℝ) (y : Steps 1) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (exp (-(c * cloneTime b d y n)))

private lemma measurable_cloneTime (b d : ℝ≥0) (n : ℕ) :
    Measurable (fun y ↦ cloneTime b d y n) :=
  (measurable_clone_past_time b d n).mono (cloneFiltration.le n) le_rfl

private lemma measurable_cloneCount (n : ℕ) : Measurable (fun y : Steps 1 ↦ cloneCount y n) :=
  (measurable_pi_apply 1).comp
    ((measurable_clone_past_state n).mono (cloneFiltration.le n) le_rfl)

private lemma measurable_cloneAt (b d : ℝ≥0) (a : ℝ) : Measurable (cloneAt b d a) := by
  refine Measurable.ennreal_toReal (Measurable.tsum fun n ↦ ?_)
  refine Measurable.ite ((measurableSet_le (measurable_cloneTime b d n) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_cloneTime b d (n + 1)))) ?_ measurable_const
  exact (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp (measurable_cloneCount n)

private lemma measurable_cloneJumps (b d : ℝ≥0) (α β : ℝ) :
    Measurable (cloneJumps b d α β) :=
  Measurable.tsum fun n ↦ Measurable.ite
    ((measurableSet_lt measurable_const (measurable_cloneTime b d (n + 1))).inter
      (measurableSet_le (measurable_cloneTime b d (n + 1)) measurable_const))
    measurable_const measurable_const

private lemma measurable_cloneXi (b d : ℝ≥0) (c : ℝ) : Measurable (cloneXi b d c) :=
  Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp
    ((measurable_cloneTime b d n).const_mul c).neg.exp

private lemma cloneJumps_le (b d : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (α β : ℝ) (y : Steps 1) :
    cloneJumps b d α β y ≤ ENNReal.ofReal (exp (δ * β)) * cloneXi b d δ y := by
  unfold cloneJumps cloneXi
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (tsum_le_tsum fun n ↦ ?_)
    (tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun n ↦
      ENNReal.ofReal (exp (δ * β)) * ENNReal.ofReal (exp (-(δ * cloneTime b d y n)))))
  simp only
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [one_le_exp_iff]
    nlinarith [h.2]
  · exact zero_le

private lemma ae_cloneXi_lt_top (b d : ℝ≥0) {c : ℝ} (hc : 0 < c) (hcl : (b : ℝ) - d < c) :
    ∀ᵐ y ∂exactMeasure (cloneRates b d) 1, cloneXi b d c y < ⊤ :=
  ae_lt_top (measurable_cloneXi b d c) (clone_lintegral_xi_lt_top b d hc hcl).ne

private lemma cloneCount_diff_le {s : ℕ → ℕ}
    (hs : ∀ n, s (n + 1) ≤ s n + 1 ∧ s n ≤ s (n + 1) + 1) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    |(s k₂ : ℝ) - s k₁| ≤ k₂ - k₁ := by
  obtain ⟨m, rfl⟩ : ∃ m, k₂ = k₁ + m := ⟨k₂ - k₁, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hs (k₁ + m)
    have e1 : (s (k₁ + (m + 1)) : ℝ) ≤ s (k₁ + m) + 1 := by exact_mod_cast h1.1
    have e2 : (s (k₁ + m) : ℝ) ≤ s (k₁ + (m + 1)) + 1 := by exact_mod_cast h1.2
    have ih' := ih (by omega)
    rw [abs_le] at ih' ⊢
    push_cast at ih' ⊢
    constructor <;> linarith [ih'.1, ih'.2]

private lemma clone_good_facts (b d : ℝ≥0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hδl : (b : ℝ) - d < δ) (hεl : (b : ℝ) - d < ε) :
    ∀ᵐ y ∂exactMeasure (cloneRates b d) 1,
      (∀ a, 0 ≤ a → cloneAt b d a y = cellCount (cloneRates b d) 1 1 y a) ∧
      (∀ α u β, 0 ≤ α → α ≤ u → u < β →
        |(cellCount (cloneRates b d) 1 1 y u : ℝ) - cellCount (cloneRates b d) 1 1 y α| ≤
          (cloneJumps b d α β y).toReal) ∧
      (∀ u, 0 ≤ u → (cellCount (cloneRates b d) 1 1 y u : ℝ) ≤
          exp (ε * u) * (1 + (cloneXi b d ε y).toReal)) ∧
      cloneXi b d δ y < ⊤ := by
  filter_upwards [ae_clone_good b d, ae_cloneXi_lt_top b d hδ hδl,
    ae_cloneXi_lt_top b d hε hεl] with y hy hXδ hXε
  obtain ⟨hτ, hτmono, hz, hstep, hpath⟩ := hy
  have hτ0 : cloneTime b d y 0 = 0 := by simp [cloneTime, JumpHold.jumpTime]
  refine ⟨fun a ha ↦ ?_, fun α u β hα hαu huβ ↦ ?_, fun u hu ↦ ?_, hXδ⟩
  · obtain ⟨k, hk1, hk2, hYk⟩ := hpath a ha
    rw [hYk, cloneAt, tsum_eq_single k]
    · simp [hk1, hk2]
    · intro n hn
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hn with h | h
      · have := hτmono (show n + 1 ≤ k by omega)
        linarith
      · have := hτmono (show k + 1 ≤ n by omega)
        linarith
  · obtain ⟨k₁, h11, h12, hY1⟩ := hpath α hα
    obtain ⟨k₂, h21, h22, hY2⟩ := hpath u (hα.trans hαu)
    have hk : k₁ ≤ k₂ := by
      by_contra! h
      have := hτmono (show k₂ + 1 ≤ k₁ by omega)
      linarith
    rw [hY1, hY2]
    refine (cloneCount_diff_le hstep hk).trans ?_
    have hfin : cloneJumps b d α β y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXδ.ne)
        (cloneJumps_le b d hδ.le α β y)
    have hge : ((k₂ - k₁ : ℕ) : ℝ≥0∞) ≤ cloneJumps b d α β y := by
      unfold cloneJumps
      refine le_trans ?_ (sum_le_tsum (Ico k₁ k₂))
      rw [sum_congr rfl fun n hn ↦ ite_eq_left (show α < cloneTime b d y (n + 1) ∧
          cloneTime b d y (n + 1) ≤ β from ⟨lt_of_lt_of_le h12 (hτmono (by
            simp only [Finset.mem_Ico] at hn; omega)), (hτmono (by
              simp only [Finset.mem_Ico] at hn; omega)
            |>.trans h21).trans huβ.le⟩), sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have := ENNReal.toReal_mono hfin hge
    rw [ENNReal.toReal_natCast, Nat.cast_sub hk] at this
    exact this
  · obtain ⟨k, hk1, hk2, hYk⟩ := hpath u hu
    rw [hYk]
    have hsN := count_le_succ (s := cloneCount y) rfl (fun n ↦ (hstep n).1) k
    have hcnt := exp_mul_count_le hτmono hε.le hk1
    have hle1 := sum_range_ofReal_le_tsum (τ := cloneTime b d y) ε k
    have hX : ∑ n ∈ range k, exp (-(ε * cloneTime b d y (n + 1))) ≤
        (cloneXi b d ε y).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hXε.ne]
      exact hle1
    have he1 : exp (-(ε * u)) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hε.le hu
    have hkey : exp (-(ε * u)) * cloneCount y k ≤ 1 + (cloneXi b d ε y).toReal := by
      have : exp (-(ε * u)) * cloneCount y k ≤ exp (-(ε * u)) * (1 + k) :=
        mul_le_mul_of_nonneg_left hsN (exp_pos _).le
      nlinarith
    have hpos := exp_pos (ε * u)
    rw [exp_neg] at hkey
    rw [← div_le_iff₀' hpos]
    rw [div_eq_inv_mul]
    exact hkey

private noncomputable def binWeight (δ : ℝ) (m j : ℕ) : ℝ :=
  exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) - exp (-(δ * (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1))))

private lemma tendsto_cesaro_shift {cnt : ℝ → ℕ} {δ : ℝ} (hcntlim : Tendsto cnt atTop atTop)
    (hshift : ∀ a, Tendsto (fun t ↦ (cnt (t - a) : ℝ) / cnt t) atTop (𝓝 (exp (-(δ * a)))))
    {X : ℕ → ℝ} {μ : ℝ} (hX : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, X k) / n) atTop (𝓝 μ))
    (a : ℝ) :
    Tendsto (fun t ↦ (∑ k ∈ range (cnt (t - a)), X k) / cnt t) atTop
      (𝓝 (μ * exp (-(δ * a)))) := by
  have h := (hX.comp (hcntlim.comp (tendsto_sub_const_atTop' a))).mul (hshift a)
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos (cnt (t - a)) with h0 | h0
  · simp [h0]
  · have : (cnt (t - a) : ℝ) ≠ 0 := by positivity
    field_simp

private lemma sum_range_eq_bins {c : ℕ → ℕ} {J : ℕ} (hc : ∀ j < J, c (j + 1) ≤ c j)
    (g : ℕ → ℝ) :
    ∑ k ∈ range (c 0), g k = ∑ k ∈ range (c J), g k +
      ∑ j ∈ range J, ∑ k ∈ Ico (c (j + 1)) (c j), g k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih fun j hj ↦ hc j (by omega), sum_range_succ,
      ← sum_range_add_sum_Ico g (hc J (by omega))]
    ring

private lemma case_sub_core {T : ℕ → ℝ} {cnt : ℝ → ℕ} {δ ε K : ℝ}
    (hε0 : 0 ≤ ε) (hεδ : ε < δ)
    (hTm : Monotone T) (hcnt : ∀ s, 0 ≤ s → ∀ k, T k ≤ s ↔ k < cnt s)
    (hcntlim : Tendsto cnt atTop atTop)
    (hcntexp : Tendsto (fun t ↦ (cnt t : ℝ) * exp (-(ε * t))) atTop atTop)
    (hshift : ∀ a, Tendsto (fun t ↦ (cnt (t - a) : ℝ) / cnt t) atTop (𝓝 (exp (-(δ * a)))))
    (htail : ∀ a, Tendsto (fun t ↦ exp (ε * t) *
      (∑ k ∈ range (cnt (t - a)), exp (-(ε * T k))) / cnt t) atTop
        (𝓝 (exp (-((δ - ε) * a)) * (δ / (δ - ε)))))
    (y : ℕ → ℝ → ℝ) (P Q : ℕ → ℕ → ℕ → ℝ) (Benv : ℕ → ℝ) (p q : ℕ → ℕ → ℝ) (β : ℝ)
    (hy0 : ∀ k u, 0 ≤ y k u)
    (hPQ : ∀ (m j k : ℕ) (u : ℝ), (j : ℝ) / ((m : ℝ) + 1) ≤ u →
      u < ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) →
      |y k u - P m j k| ≤ Q m j k)
    (hB : ∀ k u, 0 ≤ u → y k u ≤ exp (ε * u) * Benv k)
    (hPc : ∀ m j, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, P m j k) / n) atTop (𝓝 (p m j)))
    (hQc : ∀ m j, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, Q m j k) / n) atTop (𝓝 (q m j)))
    (hBc : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, Benv k) / n) atTop (𝓝 β))
    (hK : ∀ η > 0, ∃ m : ℕ,
      K - η < ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j - q m j) ∧
      ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j + q m j) +
        β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))) < K + η) :
    Tendsto (fun t ↦ (∑ k ∈ range (cnt t), y k (t - T k)) / cnt t) atTop (𝓝 K) := by
  let a : ℕ → ℝ := fun k ↦ exp (-(ε * T k))
  let A : ℕ → ℝ := fun n ↦ ∑ k ∈ range n, a k
  have ha : Antitone a := fun i j hij ↦
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hTm hij) hε0))
  have ha0 : ∀ k, 0 < a k := fun k ↦ exp_pos _
  have hAmono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
    simp only [A, sum_range_succ]
    linarith [ha0 n]
  have hAcnt : Tendsto (fun t ↦ A (cnt t)) atTop atTop := by
    have h0 := htail 0
    simp only [mul_zero, neg_zero, exp_zero, one_mul, sub_zero] at h0
    have hpos : 0 < δ / (δ - ε) := div_pos (by linarith) (by linarith)
    refine (hcntexp.atTop_mul_pos hpos h0).congr' ?_
    filter_upwards [hcntexp.eventually_gt_atTop 0] with t ht
    have hc : (cnt t : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at ht
      exact lt_irrefl _ ht
    have he : exp (-(ε * t)) * exp (ε * t) = 1 := by rw [← exp_add]; simp
    change (cnt t : ℝ) * exp (-(ε * t)) * (exp (ε * t) * A (cnt t) / cnt t) = A (cnt t)
    calc (cnt t : ℝ) * exp (-(ε * t)) * (exp (ε * t) * A (cnt t) / cnt t)
        = (exp (-(ε * t)) * exp (ε * t)) * A (cnt t) * ((cnt t : ℝ) / cnt t) := by ring
      _ = A (cnt t) := by rw [he, div_self hc]; ring
  have hAlim : Tendsto A atTop atTop := tendsto_atTop_atTop_of_monotone hAmono fun b ↦ by
    obtain ⟨t, ht⟩ := (hAcnt.eventually_ge_atTop b).exists
    exact ⟨cnt t, ht⟩
  have hblock : ∀ {X : ℕ → ℝ} {μ : ℝ},
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, X k) / n) atTop (𝓝 μ) →
      ∀ c c' : ℝ, 0 ≤ c → c ≤ c' →
      Tendsto (fun t ↦ (∑ k ∈ Ico (cnt (t - c')) (cnt (t - c)), X k) / cnt t) atTop
        (𝓝 (μ * (exp (-(δ * c)) - exp (-(δ * c'))))) := by
    intro X μ hX c c' hc hcc
    have h := (tendsto_cesaro_shift hcntlim hshift hX c).sub
      (tendsto_cesaro_shift hcntlim hshift hX c')
    rw [← mul_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop c'] with t ht
    rw [sum_Ico_eq_sub _ (cnt_mono_of_iff hcnt (by linarith) (by linarith)), sub_div]
  apply tendsto_of_forall_bounds
  intro η hη
  obtain ⟨m, hKlo, hKup⟩ := hK η hη
  let J : ℕ := (m + 1) ^ 2
  let pt : ℕ → ℝ := fun j ↦ (j : ℝ) / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hptJ : pt J = (m : ℝ) + 1 := by
    simp only [pt, J]
    push_cast
    field_simp
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hpt_nonneg : ∀ j, 0 ≤ pt j := fun j ↦ by positivity
  have hpt_mono : ∀ j, pt j ≤ pt (j + 1) := fun j ↦ by
    simp only [pt]
    gcongr
    exact_mod_cast Nat.le_succ j
  let lo : ℝ → ℝ := fun t ↦ ∑ j ∈ range J,
    (∑ k ∈ Ico (cnt (t - pt (j + 1))) (cnt (t - pt j)), (P m j k - Q m j k)) / cnt t
  let tailf : ℝ → ℝ := fun t ↦
    exp (ε * t) * (∑ k ∈ range (cnt (t - pt J)), a k * Benv k) / cnt t
  let up : ℝ → ℝ := fun t ↦ ∑ j ∈ range J,
    (∑ k ∈ Ico (cnt (t - pt (j + 1))) (cnt (t - pt j)), (P m j k + Q m j k)) / cnt t + tailf t
  have hlo : Tendsto lo atTop
      (𝓝 (∑ j ∈ range J, binWeight δ m j * (p m j - q m j))) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have h := hblock (X := fun k ↦ P m j k - Q m j k) (μ := p m j - q m j)
      (by
        have := (hPc m j).sub (hQc m j)
        refine this.congr fun n ↦ ?_
        rw [sum_sub_distrib, sub_div]) (pt j) (pt (j + 1)) (hpt_nonneg j) (hpt_mono j)
    rw [mul_comm] at h
    exact h
  have htl : Tendsto tailf atTop
      (𝓝 (β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))))) := by
    have hw := (tendsto_weighted_average ha hAlim hBc).comp
      (hcntlim.comp (tendsto_sub_const_atTop' (pt J)))
    have h := hw.mul (htail (pt J))
    rw [show exp (-((δ - ε) * pt J)) = exp (-((δ - ε) * ((m : ℝ) + 1))) by rw [hptJ]] at h
    refine h.congr' ?_
    filter_upwards [(hAlim.comp (hcntlim.comp
      (tendsto_sub_const_atTop' (pt J)))).eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply] at ht ⊢
    simp only [tailf]
    change (∑ k ∈ range (cnt (t - pt J)), a k * Benv k) / A (cnt (t - pt J)) *
      (exp (ε * t) * A (cnt (t - pt J)) / cnt t) = _
    field_simp
  have hupl : Tendsto up atTop (𝓝 (∑ j ∈ range J, binWeight δ m j * (p m j + q m j) +
      β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))))) := by
    refine Tendsto.add (tendsto_finsetSum _ fun j _ ↦ ?_) htl
    have h := hblock (X := fun k ↦ P m j k + Q m j k) (μ := p m j + q m j)
      (by
        have := (hPc m j).add (hQc m j)
        refine this.congr fun n ↦ ?_
        rw [sum_add_distrib, add_div]) (pt j) (pt (j + 1)) (hpt_nonneg j) (hpt_mono j)
    rw [mul_comm] at h
    exact h
  refine ⟨lo, up, _, _, hKlo, hKup, hlo, hupl, ?_⟩
  filter_upwards [eventually_ge_atTop (pt J), (hcntlim.eventually_gt_atTop 0)] with t ht hct
  have hct' : (0 : ℝ) < cnt t := by exact_mod_cast hct
  let c : ℕ → ℕ := fun j ↦ cnt (t - pt j)
  have hpt_le : ∀ j ≤ J, pt j ≤ pt J := fun j hj ↦ by
    simp only [pt]
    gcongr
  have hc : ∀ j < J, c (j + 1) ≤ c j := fun j hj ↦
    cnt_mono_of_iff hcnt (by linarith [hpt_le (j + 1) hj]) (by linarith [hpt_mono j])
  have hc0 : c 0 = cnt t := by simp [c, hpt0]
  have hdec := sum_range_eq_bins hc (fun k ↦ y k (t - T k))
  rw [hc0] at hdec
  have hbin : ∀ j < J, ∀ k ∈ Finset.Ico (c (j + 1)) (c j),
      pt j ≤ t - T k ∧ t - T k < pt (j + 1) := by
    intro j hj k hk
    rw [Finset.mem_Ico] at hk
    have h1 : T k ≤ t - pt j := (hcnt _ (by linarith [hpt_le j hj.le]) k).2 hk.2
    have h2 : ¬ T k ≤ t - pt (j + 1) := fun h ↦
      absurd ((hcnt _ (by linarith [hpt_le (j + 1) hj]) k).1 h) (not_lt.2 hk.1)
    constructor <;> linarith
  have hlow : ∑ j ∈ range J, ∑ k ∈ Finset.Ico (c (j + 1)) (c j), (P m j k - Q m j k) ≤
      ∑ k ∈ range (cnt t), y k (t - T k) := by
    rw [hdec]
    refine le_add_of_nonneg_of_le (sum_nonneg fun k _ ↦ hy0 _ _) ?_
    refine sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := hbin j (mem_range.1 hj) k hk
    have := hPQ m j k (t - T k) h1 h2
    rw [abs_le] at this
    linarith [this.1]
  have hupp : ∑ k ∈ range (cnt t), y k (t - T k) ≤
      ∑ j ∈ range J, ∑ k ∈ Finset.Ico (c (j + 1)) (c j), (P m j k + Q m j k) +
        exp (ε * t) * ∑ k ∈ range (cnt (t - pt J)), a k * Benv k := by
    rw [hdec, add_comm]
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ ?_
      obtain ⟨h1, h2⟩ := hbin j (mem_range.1 hj) k hk
      have := hPQ m j k (t - T k) h1 h2
      rw [abs_le] at this
      linarith [this.2]
    · rw [mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hkT : T k ≤ t - pt J := (hcnt _ (by linarith) k).2 (mem_range.1 hk)
      have h := hB k (t - T k) (by linarith [hpt_nonneg J])
      have he : exp (ε * (t - T k)) = exp (ε * t) * a k := by
        simp only [a]
        rw [← exp_add]
        ring_nf
      rw [he] at h
      linarith
  constructor
  · simp only [lo, ← sum_div]
    exact div_le_div_of_nonneg_right hlow hct'.le
  · simp only [up, tailf, ← sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hupp hct'.le

/-! ### Bins along a clone path -/

private lemma hasDerivAt_neg_exp_neg_mul (c s : ℝ) :
    HasDerivAt (fun s ↦ -exp (-(c * s))) (c * exp (-(c * s))) s := by
  have h : HasDerivAt (fun s ↦ -(c * s)) (-c) s := by
    have h0 := ((hasDerivAt_id s).const_mul c).neg
    simp only [mul_one] at h0
    exact h0
  convert h.exp.neg using 1
  ring

private lemma lintegral_Ico_exp {δ : ℝ} (hδ : 0 ≤ δ) {α β : ℝ} (hαβ : α ≤ β) :
    ∫⁻ a in Ico α β, ENNReal.ofReal (δ * exp (-(δ * a))) =
      ENNReal.ofReal (exp (-(δ * α)) - exp (-(δ * β))) := by
  have hcont : Continuous fun a : ℝ ↦ δ * exp (-(δ * a)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := α) (b := β)).mono_set Ico_subset_Icc_self)
    (ae_of_all _ fun a ↦ by positivity), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ ↦ hasDerivAt_neg_exp_neg_mul δ a)
      (hcont.intervalIntegrable _ _)]
  congr 1
  ring

private lemma lintegral_Ici_exp_tail {δ ε : ℝ} (hδ : 0 ≤ δ) (hεδ : ε < δ) (α : ℝ) :
    ∫⁻ a in Ici α, ENNReal.ofReal (δ * exp (-(δ * a)) * exp (ε * a)) =
      ENNReal.ofReal (δ / (δ - ε) * exp (-((δ - ε) * α))) := by
  have hfun : ∀ a : ℝ, δ * exp (-(δ * a)) * exp (ε * a) = δ * exp ((-(δ - ε)) * a) := by
    intro a
    rw [mul_assoc, ← exp_add]
    ring_nf
  have hneg : -(δ - ε) < 0 := by linarith
  simp_rw [hfun]
  rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi hneg α).const_mul δ) (ae_of_all _ fun a ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi hneg α]
  congr 1
  have : δ - ε ≠ 0 := by linarith
  field_simp

private lemma lintegral_Ici_eq_bins (f : ℝ → ℝ≥0∞) (pt : ℕ → ℝ) (hpt : Monotone pt) (J : ℕ) :
    ∫⁻ a in Ici (pt 0), f a = (∑ j ∈ range J, ∫⁻ a in Ico (pt j) (pt (j + 1)), f a) +
      ∫⁻ a in Ici (pt J), f a := by
  induction J with
  | zero => simp only [range_zero, sum_empty, zero_add]
  | succ J ih =>
    have hdisj : Disjoint (Ico (pt J) (pt (J + 1))) (Ici (pt (J + 1))) :=
      Set.disjoint_left.2 fun x hx hx' ↦ (not_le.2 hx.2) hx'
    have hsplit : ∫⁻ a in Ici (pt J), f a =
        (∫⁻ a in Ico (pt J) (pt (J + 1)), f a) + ∫⁻ a in Ici (pt (J + 1)), f a := by
      rw [← lintegral_union measurableSet_Ici hdisj, Ico_union_Ici_eq_Ici (hpt (Nat.le_succ J))]
    rw [ih, hsplit, sum_range_succ, add_assoc]

private lemma lintegral_path_eq_phi {b d : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) {y : Steps 1}
    (hτmono : Monotone (cloneTime b d y))
    (hz : ∀ n, ctmcJumpChain (initialState 1) y n 0 = 0)
    (hpath : ∀ u, 0 ≤ u → ∃ k, cloneTime b d y k ≤ u ∧ u < cloneTime b d y (k + 1) ∧
      cellCount (cloneRates b d) 1 1 y u = cloneCount y k) :
    ∫⁻ a in Ici 0, ENNReal.ofReal (δ * exp (-(δ * a)) * cellCount (cloneRates b d) 1 1 y a) =
      ∑' n, ENNReal.ofReal ((cloneSize (ctmcJumpChain (initialState 1) y n) : ℝ) *
        (exp (-(δ * cloneTime b d y n)) - exp (-(δ * cloneTime b d y (n + 1))))) := by
  have hτ0 : cloneTime b d y 0 = 0 := by simp [cloneTime, JumpHold.jumpTime]
  have hcover : Ici (0 : ℝ) = ⋃ n, Ico (cloneTime b d y n) (cloneTime b d y (n + 1)) := by
    ext a
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ha
      obtain ⟨k, hk1, hk2, _⟩ := hpath a ha
      exact ⟨k, hk1, hk2⟩
    · rintro ⟨n, hn, _⟩
      exact (hτ0 ▸ hτmono (Nat.zero_le n)).trans hn
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦
      Ico (cloneTime b d y n) (cloneTime b d y (n + 1))) := by
    intro i j hij
    refine Set.disjoint_left.2 fun a hai haj ↦ ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have := hτmono (show i + 1 ≤ j by omega)
      linarith [hai.2, haj.1]
    · have := hτmono (show j + 1 ≤ i by omega)
      linarith [hai.1, haj.2]
  rw [hcover, lintegral_iUnion (fun n ↦ measurableSet_Ico) hdisj]
  congr 1
  funext n
  have hY : EqOn (fun a ↦ ENNReal.ofReal (δ * exp (-(δ * a)) *
      cellCount (cloneRates b d) 1 1 y a))
      (fun a ↦ ENNReal.ofReal (cloneCount y n) * ENNReal.ofReal (δ * exp (-(δ * a))))
      (Ico (cloneTime b d y n) (cloneTime b d y (n + 1))) := by
    intro a ha
    have ha0 : 0 ≤ a := (hτ0 ▸ hτmono (Nat.zero_le n)).trans ha.1
    obtain ⟨k, hk1, hk2, hYk⟩ := hpath a ha0
    have hkn : k = n := by
      rcases lt_trichotomy k n with h | h | h
      · have := hτmono (show k + 1 ≤ n by omega)
        linarith [ha.1]
      · exact h
      · have := hτmono (show n + 1 ≤ k by omega)
        linarith [ha.2]
    simp only
    rw [hYk, hkn, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ico hY, lintegral_const_mul _ (by fun_prop),
    lintegral_Ico_exp hδ (hτmono (Nat.le_succ n)), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  simp [cloneSize, hz n, cloneCount]

private lemma binWeight_le {δ : ℝ} (hδ : 0 ≤ δ) (m j : ℕ) {τ : ℝ}
    (hτ : τ ≤ ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) :
    binWeight δ m j ≤ δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1)) * exp (-(δ * τ)) := by
  set h : ℝ := 1 / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj : ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) = (j : ℝ) / ((m : ℝ) + 1) + h := by
    simp only [h]
    push_cast
    ring
  unfold binWeight
  rw [hj]
  have e1 : exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1) + h))) =
      exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) * exp (-(δ * h)) := by
    rw [← exp_add]
    ring_nf
  have e2 : 1 - exp (-(δ * h)) ≤ δ * h := by
    have := add_one_le_exp (-(δ * h))
    linarith
  have e3 : exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) ≤ exp (δ * h) * exp (-(δ * τ)) := by
    rw [← exp_add]
    apply exp_le_exp.2
    rw [hj] at hτ
    nlinarith
  have hdh : δ / ((m : ℝ) + 1) = δ * h := by simp only [h]; ring
  rw [e1, hdh]
  have hpos := exp_pos (-(δ * ((j : ℝ) / ((m : ℝ) + 1))))
  have hδh : 0 ≤ δ * h := by positivity
  calc exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) -
        exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) * exp (-(δ * h))
      = exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) * (1 - exp (-(δ * h))) := by ring
    _ ≤ exp (-(δ * ((j : ℝ) / ((m : ℝ) + 1)))) * (δ * h) :=
        mul_le_mul_of_nonneg_left e2 hpos.le
    _ ≤ exp (δ * h) * exp (-(δ * τ)) * (δ * h) := mul_le_mul_of_nonneg_right e3 hδh
    _ = δ * h * exp (δ * h) * exp (-(δ * τ)) := by ring

private lemma sum_binWeight_jumps_le (b d : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (m J : ℕ)
    (y : Steps 1) :
    ∑ j ∈ range J, ENNReal.ofReal (binWeight δ m j) *
        cloneJumps b d ((j : ℝ) / ((m : ℝ) + 1)) (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y ≤
      ENNReal.ofReal (δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1))) * cloneXi b d δ y := by
  set C := δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1))
  have hC : 0 ≤ C := by positivity
  unfold cloneJumps cloneXi
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine le_trans (tsum_le_tsum fun n ↦ ?_) (tsum_comp_le_tsum_of_injective
    (add_left_injective 1) (fun n ↦ ENNReal.ofReal C *
      ENNReal.ofReal (exp (-(δ * cloneTime b d y n)))))
  simp only
  set τ := cloneTime b d y (n + 1)
  have hterm : ∀ j ∈ range J, ENNReal.ofReal (binWeight δ m j) *
      (if (j : ℝ) / ((m : ℝ) + 1) < τ ∧ τ ≤ ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) then 1 else 0) ≤
      ENNReal.ofReal C * ENNReal.ofReal (exp (-(δ * τ))) *
        (if (j : ℝ) / ((m : ℝ) + 1) < τ ∧ τ ≤ ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) then 1 else 0) := by
    intro j _
    split_ifs with hj
    · rw [mul_one, mul_one, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (binWeight_le hδ m j hj.2)
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  conv_rhs => rw [← mul_one (ENNReal.ofReal C * ENNReal.ofReal (exp (-(δ * τ))))]
  gcongr
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  refine Finset.card_le_one.2 fun i hi j hj ↦ ?_
  simp only [Finset.mem_filter] at hi hj
  push_cast at hi hj
  by_contra hne
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    have : ((i : ℝ) + 1) / ((m : ℝ) + 1) ≤ (j : ℝ) / ((m : ℝ) + 1) := by gcongr
    linarith [hi.2.2, hj.2.1]
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
    have : ((j : ℝ) + 1) / ((m : ℝ) + 1) ≤ (i : ℝ) / ((m : ℝ) + 1) := by gcongr
    linarith [hj.2.2, hi.2.1]

private noncomputable def clonePhi (b d : ℝ≥0) (δ : ℝ) (y : Steps 1) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal ((cloneSize (ctmcJumpChain (initialState 1) y n) : ℝ) *
    (exp (-(δ * cloneTime b d y n)) - exp (-(δ * cloneTime b d y (n + 1)))))

private lemma measurable_clonePhi (b d : ℝ≥0) (δ : ℝ) : Measurable (clonePhi b d δ) := by
  refine Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp ?_
  exact ((measurable_of_countable (fun z : CloneState ↦ (cloneSize z : ℝ))).comp
    ((measurable_clone_past_state n).mono (cloneFiltration.le n) le_rfl)).mul
    (((measurable_cloneTime b d n).const_mul δ).neg.exp.sub
      ((measurable_cloneTime b d (n + 1)).const_mul δ).neg.exp)

private lemma clone_bins_pathwise {b d : ℝ≥0} {δ ε : ℝ} (hδ : 0 < δ) (hεδ : ε < δ) (m : ℕ)
    {y : Steps 1}
    (hτmono : Monotone (cloneTime b d y))
    (hz : ∀ n, ctmcJumpChain (initialState 1) y n 0 = 0)
    (hpath : ∀ u, 0 ≤ u → ∃ k, cloneTime b d y k ≤ u ∧ u < cloneTime b d y (k + 1) ∧
      cellCount (cloneRates b d) 1 1 y u = cloneCount y k)
    (hat : ∀ a, 0 ≤ a → cloneAt b d a y = cellCount (cloneRates b d) 1 1 y a)
    (hjump : ∀ α u β, 0 ≤ α → α ≤ u → u < β →
      |(cellCount (cloneRates b d) 1 1 y u : ℝ) - cellCount (cloneRates b d) 1 1 y α| ≤
        (cloneJumps b d α β y).toReal)
    (henv : ∀ u, 0 ≤ u → (cellCount (cloneRates b d) 1 1 y u : ℝ) ≤
      exp (ε * u) * (1 + (cloneXi b d ε y).toReal))
    (hXδ : cloneXi b d δ y < ⊤) (hΦ : clonePhi b d δ y < ⊤) :
    ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j *
        (cloneAt b d ((j : ℝ) / ((m : ℝ) + 1)) y + (cloneJumps b d ((j : ℝ) / ((m : ℝ) + 1))
          (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y).toReal) ≤
      (clonePhi b d δ y).toReal + 2 * (δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1))) *
        (cloneXi b d δ y).toReal ∧
    (clonePhi b d δ y).toReal - δ / (δ - ε) * exp (-((δ - ε) * ((m : ℝ) + 1))) *
        (1 + (cloneXi b d ε y).toReal) -
      2 * (δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1))) * (cloneXi b d δ y).toReal ≤
    ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j *
        (cloneAt b d ((j : ℝ) / ((m : ℝ) + 1)) y - (cloneJumps b d ((j : ℝ) / ((m : ℝ) + 1))
          (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y).toReal) := by
  set J := (m + 1) ^ 2
  let pt : ℕ → ℝ := fun j ↦ (j : ℝ) / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpt_mono : Monotone pt := fun i j hij ↦ by
    simp only [pt]
    gcongr
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hpt_nonneg : ∀ j, 0 ≤ pt j := fun j ↦ by positivity
  have hptJ : pt J = (m : ℝ) + 1 := by
    simp only [pt, J]
    push_cast
    field_simp
  have hptsucc : ∀ j, pt (j + 1) = ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := fun j ↦ rfl
  let Y : ℝ → ℝ := fun a ↦ (cellCount (cloneRates b d) 1 1 y a : ℝ)
  let jc : ℕ → ℝ := fun j ↦ (cloneJumps b d (pt j) (pt (j + 1)) y).toReal
  let f : ℝ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (δ * exp (-(δ * a)) * Y a)
  let I : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ a in Ico (pt j) (pt (j + 1)), f a
  let Itail : ℝ≥0∞ := ∫⁻ a in Ici (pt J), f a
  set C := δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1)) with hC_def
  have hC : 0 ≤ C := by positivity
  have hdec : clonePhi b d δ y = (∑ j ∈ range J, I j) + Itail := by
    have h := lintegral_Ici_eq_bins f pt hpt_mono J
    rw [hpt0, lintegral_path_eq_phi hδ.le hτmono hz hpath] at h
    exact h
  have hIfin : ∀ j ∈ range J, I j ≠ ⊤ := fun j hj ↦ ne_top_of_le_ne_top hΦ.ne
    (hdec ▸ le_add_right (single_le_sum (f := I) (fun _ _ ↦ zero_le) hj))
  have hTfin : Itail ≠ ⊤ := ne_top_of_le_ne_top hΦ.ne (hdec ▸ le_add_self)
  have hΦreal : (clonePhi b d δ y).toReal = (∑ j ∈ range J, (I j).toReal) + Itail.toReal := by
    rw [hdec, ENNReal.toReal_add (ENNReal.sum_ne_top.2 hIfin) hTfin,
      ENNReal.toReal_sum hIfin]
  have hw0 : ∀ j, 0 ≤ binWeight δ m j := fun j ↦ by
    unfold binWeight
    rw [sub_nonneg]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hpt_mono (Nat.le_succ j)) hδ.le))
  have hjc0 : ∀ j, 0 ≤ jc j := fun j ↦ ENNReal.toReal_nonneg
  have hY0 : ∀ a, 0 ≤ Y a := fun a ↦ Nat.cast_nonneg _
  have hIup : ∀ j, I j ≤ ENNReal.ofReal (binWeight δ m j * (Y (pt j) + jc j)) := by
    intro j
    calc I j ≤ ∫⁻ a in Ico (pt j) (pt (j + 1)),
          ENNReal.ofReal (δ * exp (-(δ * a))) * ENNReal.ofReal (Y (pt j) + jc j) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun a ha ↦ ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h := hjump (pt j) a (pt (j + 1)) (hpt_nonneg j) ha.1 ha.2
          rw [abs_le] at h
          exact mul_le_mul_of_nonneg_left (by linarith [h.2]) (by positivity)
      _ = _ := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_Ico_exp hδ.le
            (hpt_mono (Nat.le_succ j)), ← ENNReal.ofReal_mul]
          · rfl
          · unfold binWeight at hw0
            exact hw0 j
  have hIlow : ∀ j, ENNReal.ofReal (binWeight δ m j * (Y (pt j) - jc j)) ≤ I j := by
    intro j
    calc ENNReal.ofReal (binWeight δ m j * (Y (pt j) - jc j))
        = ∫⁻ a in Ico (pt j) (pt (j + 1)),
          ENNReal.ofReal (δ * exp (-(δ * a))) * ENNReal.ofReal (Y (pt j) - jc j) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_Ico_exp hδ.le
            (hpt_mono (Nat.le_succ j)), ← ENNReal.ofReal_mul]
          · rfl
          · unfold binWeight at hw0
            exact hw0 j
      _ ≤ I j := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun a ha ↦ ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h := hjump (pt j) a (pt (j + 1)) (hpt_nonneg j) ha.1 ha.2
          rw [abs_le] at h
          exact mul_le_mul_of_nonneg_left (by linarith [h.1]) (by positivity)
  have hTup : Itail ≤ ENNReal.ofReal (δ / (δ - ε) * exp (-((δ - ε) * pt J)) *
      (1 + (cloneXi b d ε y).toReal)) := by
    calc Itail ≤ ∫⁻ a in Ici (pt J), ENNReal.ofReal (δ * exp (-(δ * a)) * exp (ε * a)) *
          ENNReal.ofReal (1 + (cloneXi b d ε y).toReal) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ici).mono fun a ha ↦ ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h := henv a ((hpt_nonneg J).trans ha)
          have : δ * exp (-(δ * a)) * Y a ≤ δ * exp (-(δ * a)) *
              (exp (ε * a) * (1 + (cloneXi b d ε y).toReal)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          linarith
      _ = _ := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_Ici_exp_tail hδ.le hεδ,
            ← ENNReal.ofReal_mul (by positivity)]
  have hjsum : ∑ j ∈ range J, binWeight δ m j * jc j ≤ C * (cloneXi b d δ y).toReal := by
    have h := sum_binWeight_jumps_le b d hδ.le m J y
    have hfin : ∀ j ∈ range J, ENNReal.ofReal (binWeight δ m j) *
        cloneJumps b d ((j : ℝ) / ((m : ℝ) + 1)) (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y ≠ ⊤ :=
      fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXδ.ne) (cloneJumps_le b d hδ.le _ _ y))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXδ.ne) h
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h2
    refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 j)]
  have hIupR : ∀ j ∈ range J, (I j).toReal ≤ binWeight δ m j * (Y (pt j) + jc j) := fun j _ ↦
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hw0 j) (add_nonneg (hY0 _) (hjc0 j))) (hIup j)
  have hIlowR : ∀ j ∈ range J, binWeight δ m j * (Y (pt j) - jc j) ≤ (I j).toReal :=
    fun j hj ↦ (ENNReal.ofReal_le_iff_le_toReal (hIfin j hj)).1 (hIlow j)
  have hTupR : Itail.toReal ≤ δ / (δ - ε) * exp (-((δ - ε) * pt J)) *
      (1 + (cloneXi b d ε y).toReal) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hTup
  have hat' : ∀ j : ℕ, cloneAt b d ((j : ℝ) / ((m : ℝ) + 1)) y = Y (pt j) :=
    fun j ↦ hat _ (hpt_nonneg j)
  simp only [hat']
  rw [hptJ] at hTupR
  have hT0 : 0 ≤ Itail.toReal := ENNReal.toReal_nonneg
  have e1 : ∑ j ∈ range J, binWeight δ m j * (Y (pt j) + jc j) =
      ∑ j ∈ range J, binWeight δ m j * (Y (pt j) - jc j) +
        2 * ∑ j ∈ range J, binWeight δ m j * jc j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have e2 := sum_le_sum hIlowR
  have e3 := sum_le_sum hIupR
  change ∑ j ∈ range J, binWeight δ m j * (Y (pt j) + jc j) ≤ _ ∧
    _ ≤ ∑ j ∈ range J, binWeight δ m j * (Y (pt j) - jc j)
  constructor
  · rw [e1, hΦreal]
    linarith
  · rw [hΦreal]
    have e4 : ∑ j ∈ range J, binWeight δ m j * (Y (pt j) - jc j) =
        ∑ j ∈ range J, binWeight δ m j * (Y (pt j) + jc j) -
          2 * ∑ j ∈ range J, binWeight δ m j * jc j := by linarith
    rw [e4]
    linarith

private lemma seededClones_subcritical {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (b d : ℝ≥0) (hl : (b : ℝ) - d < δ) :
    ∀ᵐ ω ∂seedInputMeasure b d, ∀ (f : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ f t) →
      (∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t) →
      (∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) → ∀ x : ℝ, 0 < x →
      Tendsto (fun t ↦ f t / (t ^ r * exp (δ * t))) atTop (𝓝 x) →
      Tendsto (fun t ↦ seededClones f b d ω t / (t ^ r * exp (δ * t))) atTop
        (𝓝 (x / (δ - ((b : ℝ) - d)))) := by
  set l := (b : ℝ) - d with hl_def
  let μ := exactMeasure (cloneRates b d) 1
  let ε : ℝ := (max l 0 + δ) / 2
  have hε0 : 0 < ε := by have := le_max_right l 0; simp only [ε]; linarith
  have hεl : l < ε := by have := le_max_left l 0; simp only [ε]; linarith
  have hεδ : ε < δ := by
    have : max l 0 < δ := max_lt hl hδ
    simp only [ε]
    linarith
  have hδl : 0 < δ - l := by linarith
  let pt : ℕ → ℕ → ℝ := fun m j ↦ (j : ℝ) / ((m : ℝ) + 1)
  have hpt0 : ∀ m j, 0 ≤ pt m j := fun m j ↦ by positivity
  let P : ℕ → ℕ → Steps 1 → ℝ := fun m j y ↦ cloneAt b d (pt m j) y
  let Q : ℕ → ℕ → Steps 1 → ℝ := fun m j y ↦
    (cloneJumps b d (pt m j) (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y).toReal
  let Xε : Steps 1 → ℝ := fun y ↦ (cloneXi b d ε y).toReal
  let Xδ : Steps 1 → ℝ := fun y ↦ (cloneXi b d δ y).toReal
  let Benv : Steps 1 → ℝ := fun y ↦ 1 + Xε y
  let Φ : Steps 1 → ℝ := fun y ↦ (clonePhi b d δ y).toReal
  have hXεm : Measurable Xε := (measurable_cloneXi b d ε).ennreal_toReal
  have hXδm : Measurable Xδ := (measurable_cloneXi b d δ).ennreal_toReal
  have hΦm : Measurable Φ := (measurable_clonePhi b d δ).ennreal_toReal
  have hPm : ∀ m j, Measurable (P m j) := fun m j ↦ measurable_cloneAt b d _
  have hQm : ∀ m j, Measurable (Q m j) := fun m j ↦
    (measurable_cloneJumps b d _ _).ennreal_toReal
  have hXεi : Integrable Xε μ := integrable_toReal_of_lintegral_ne_top
    (measurable_cloneXi b d ε).aemeasurable (clone_lintegral_xi_lt_top b d hε0 hεl).ne
  have hXδi : Integrable Xδ μ := integrable_toReal_of_lintegral_ne_top
    (measurable_cloneXi b d δ).aemeasurable (clone_lintegral_xi_lt_top b d hδ hl).ne
  have hΦlin : ∫⁻ y, clonePhi b d δ y ∂μ = ENNReal.ofReal (δ / (δ - l)) :=
    clone_lintegral_phi hδ hl
  have hΦi : Integrable Φ μ := integrable_toReal_of_lintegral_ne_top
    (measurable_clonePhi b d δ).aemeasurable (by rw [hΦlin]; exact ENNReal.ofReal_ne_top)
  have hΦint : ∫ y, Φ y ∂μ = δ / (δ - l) := by
    rw [integral_toReal (measurable_clonePhi b d δ).aemeasurable
      (ae_lt_top (measurable_clonePhi b d δ) (by rw [hΦlin]; exact ENNReal.ofReal_ne_top)),
      hΦlin, ENNReal.toReal_ofReal (by positivity)]
  have hBi : Integrable Benv μ := (integrable_const 1).add hXεi
  have hgood := clone_good_facts b d hδ hε0 hl hεl
  have hgood' : ∀ᵐ y ∂μ, clonePhi b d δ y < ⊤ :=
    ae_lt_top (measurable_clonePhi b d δ) (by rw [hΦlin]; exact ENNReal.ofReal_ne_top)
  have hPi : ∀ m j, Integrable (P m j) μ := by
    intro m j
    refine (hBi.const_mul (exp (ε * pt m j))).mono' (hPm m j).aestronglyMeasurable ?_
    filter_upwards [hgood] with y hy
    have h0 : 0 ≤ P m j y := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    change cloneAt b d (pt m j) y ≤ exp (ε * pt m j) * (1 + (cloneXi b d ε y).toReal)
    rw [hy.1 _ (hpt0 m j)]
    exact hy.2.2.1 _ (hpt0 m j)
  have hQi : ∀ m j, Integrable (Q m j) μ := by
    intro m j
    refine (hXδi.const_mul (exp (δ * (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1))))).mono'
      (hQm m j).aestronglyMeasurable ?_
    filter_upwards [hgood] with y hy
    have h0 : 0 ≤ Q m j y := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.2.2.2.ne)
      (cloneJumps_le b d hδ.le (pt m j) (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) y)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h
    exact h
  let p : ℕ → ℕ → ℝ := fun m j ↦ ∫ y, P m j y ∂μ
  let q : ℕ → ℕ → ℝ := fun m j ↦ ∫ y, Q m j y ∂μ
  let β : ℝ := ∫ y, Benv y ∂μ
  let X : ℝ := ∫ y, Xδ y ∂μ
  let Cm : ℕ → ℝ := fun m ↦ δ / ((m : ℝ) + 1) * exp (δ / ((m : ℝ) + 1))
  let Tm : ℕ → ℝ := fun m ↦ δ / (δ - ε) * exp (-((δ - ε) * ((m : ℝ) + 1)))
  have hpath := ae_clone_good b d
  have hexp : ∀ m, ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j + q m j) ≤
        δ / (δ - l) + 2 * Cm m * X ∧
      δ / (δ - l) - Tm m * β - 2 * Cm m * X ≤
        ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j - q m j) := by
    intro m
    have hpw := (hgood.and (hgood'.and hpath)).mono fun y hy ↦
      clone_bins_pathwise hδ hεδ m hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.2 hy.1.1 hy.1.2.1
        hy.1.2.2.1 hy.1.2.2.2 hy.2.1
    have hsumi : ∀ (s : ℝ), Integrable (fun y ↦ ∑ j ∈ range ((m + 1) ^ 2),
        binWeight δ m j * (P m j y + s * Q m j y)) μ := fun s ↦
      integrable_finsetSum _ fun j _ ↦ ((hPi m j).add ((hQi m j).const_mul s)).const_mul _
    have hint : ∀ (s : ℝ), ∫ y, (∑ j ∈ range ((m + 1) ^ 2),
        binWeight δ m j * (P m j y + s * Q m j y)) ∂μ =
        ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j + s * q m j) := by
      intro s
      have hji : ∀ j, Integrable (fun y ↦ binWeight δ m j * (P m j y + s * Q m j y)) μ :=
        fun j ↦ ((hPi m j).add ((hQi m j).const_mul s)).const_mul _
      rw [integral_finsetSum _ fun j _ ↦ hji j]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_add (hPi m j) ((hQi m j).const_mul s),
        integral_const_mul]
    constructor
    · have hR : Integrable (fun y ↦ Φ y + 2 * Cm m * Xδ y) μ := hΦi.add (hXδi.const_mul _)
      have h := integral_mono_ae (hsumi 1) hR (hpw.mono fun y hy ↦ by
        simp only [one_mul]
        exact hy.1)
      rw [hint 1, integral_add hΦi (hXδi.const_mul _), integral_const_mul, hΦint] at h
      simpa only [one_mul] using h
    · have hL1 : Integrable (fun y ↦ Φ y - Tm m * Benv y) μ := hΦi.sub (hBi.const_mul _)
      have hL : Integrable (fun y ↦ Φ y - Tm m * Benv y - 2 * Cm m * Xδ y) μ :=
        hL1.sub (hXδi.const_mul _)
      have h := integral_mono_ae hL (hsumi (-1)) (hpw.mono fun y hy ↦ by
        simp only [neg_one_mul, ← sub_eq_add_neg]
        exact hy.2)
      rw [hint (-1), integral_sub hL1 (hXδi.const_mul _), integral_sub hΦi (hBi.const_mul _),
        integral_const_mul, integral_const_mul, hΦint] at h
      simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  have herr : Tendsto (fun m : ℕ ↦ 2 * Cm m * X + Tm m * β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ δ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat δ |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun m ↦ by simp
    have h2 : Tendsto (fun m : ℕ ↦ Cm m) atTop (𝓝 0) := by
      have := h1.mul ((continuous_exp.tendsto 0).comp h1)
      simpa [Cm] using this
    have h3 : Tendsto (fun m : ℕ ↦ Tm m) atTop (𝓝 0) := by
      have hlin : Tendsto (fun m : ℕ ↦ -((δ - ε) * ((m : ℝ) + 1))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds).const_mul_atTop (sub_pos.2 hεδ))
      have := (tendsto_exp_atBot.comp hlin).const_mul (δ / (δ - ε))
      simpa [Tm] using this
    have := ((h2.const_mul 2).mul_const X).add (h3.mul_const β)
    simpa using this
  have hK : ∀ η > 0, ∃ m : ℕ,
      δ / (δ - l) - η < ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j - q m j) ∧
      ∑ j ∈ range ((m + 1) ^ 2), binWeight δ m j * (p m j + q m j) +
        β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))) < δ / (δ - l) + η := by
    intro η hη
    obtain ⟨m, hm⟩ := (herr.eventually (eventually_lt_nhds hη)).exists
    refine ⟨m, ?_, ?_⟩
    · have := (hexp m).2
      have hTβ : Tm m * β = β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))) := by
        simp only [Tm]
        ring
      linarith
    · have := (hexp m).1
      have hTβ : Tm m * β = β * (exp (-((δ - ε) * ((m : ℝ) + 1))) * (δ / (δ - ε))) := by
        simp only [Tm]
        ring
      linarith
  filter_upwards [ae_good_seeds b d, ae_clone_sequence hgood,
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun j ↦ ae_cesaro_clone (hPm m j) (hPi m j),
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun j ↦ ae_cesaro_clone (hQm m j) (hQi m j),
    ae_cesaro_clone (measurable_const.add hXεm) hBi] with ω hs hgω hPc hQc hBc
  intro f hf0 hfr hfl x hx hlim
  have hf a b ha hab := source_intervalIntegrable hfr hfl (a := a) (b := b) ha hab
  have hdiv := tendsto_cumulative_atTop hf hx hδ hr hlim
  obtain ⟨he, hS, hN⟩ := hs
  have hc := tendsto_seedCount_div hf hx hδ hr hlim hN
  have hcntexp : Tendsto (fun t ↦ (seedCount f ω.1 t : ℝ) * exp (-(ε * t))) atTop atTop := by
    have h := (tendsto_norm_atTop (sub_pos.2 hεδ) hr).atTop_mul_pos (div_pos hx hδ) hc
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hn : 0 < t ^ r * exp (δ * t) := by positivity
    have hexp' : exp ((δ - ε) * t) = exp (δ * t) * exp (-(ε * t)) := by
      rw [← exp_add]
      ring_nf
    rw [hexp']
    field_simp
  have hcore := case_sub_core (T := seedTime f ω.1) (cnt := seedCount f ω.1) (δ := δ) (ε := ε)
    (K := δ / (δ - l)) hε0.le hεδ (monotone_seedTime hf hf0 hdiv he)
    (fun s hs k ↦ seedTime_le_iff_lt_seedCount hf hf0 hdiv he hS hs k)
    (tendsto_seedCount_atTop hf hx hδ hr hlim hN) hcntexp
    (tendsto_seedCount_shift hf hx hδ hr hlim hN)
    (tendsto_weight_tail hf hf0 hx hδ hr hεδ hlim he hS hN)
    (fun k u ↦ (cellCount (cloneRates b d) 1 1 (ω.2 k) u : ℝ))
    (fun m j k ↦ P m j (ω.2 k)) (fun m j k ↦ Q m j (ω.2 k)) (fun k ↦ Benv (ω.2 k)) p q β
    (fun k u ↦ Nat.cast_nonneg _)
    (fun m j k u h1 h2 ↦ by
      have hk := hgω k
      change |_ - cloneAt b d (pt m j) (ω.2 k)| ≤ _
      rw [hk.1 _ (hpt0 m j)]
      exact hk.2.1 _ _ _ (hpt0 m j) h1 h2)
    (fun k u hu ↦ (hgω k).2.2.1 u hu) hPc hQc hBc hK
  have h := hcore.mul hc
  rw [show δ / (δ - l) * (x / δ) = x / (δ - l) by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_seedCount_atTop hf hx hδ hr hlim
    hN).eventually_gt_atTop 0] with t ht hct
  have hct' : (0 : ℝ) < seedCount f ω.1 t := by exact_mod_cast hct
  rw [seededClones_eq_sum hf0 he hS ht.le]
  have hn : 0 < t ^ r * exp (δ * t) := by positivity
  field_simp

end Helpers

section Helpers

open Set
open MathlibExt.Probability.Process

private noncomputable abbrev seeds (p : Rates) (n : ℕ) :=
  seedInputMeasure (p.α (n + 1)) (p.β (n + 1))

private lemma initial_pos (p : Rates) (h1 : p.β 1 < p.α 1) :
    ∀ᵐ ω ∂approxMeasure p, 0 < ω.1 := by
  have hnet := netRate_one_pos p h1
  have hr := div_pos hnet (alpha_pos_of_netRate_pos p hnet)
  have := isProbabilityMeasure_expMeasure hr
  unfold approxMeasure
  apply measurePreserving_fst.quasiMeasurePreserving.ae
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  simpa only [id_eq, not_lt, mul_zero, neg_zero, Real.exp_zero, sub_self] using
    measureReal_le_of_hasLaw_expMeasure hr (HasLaw.id (μ := expMeasure _)) (le_refl 0)

/-! ### The generating functional of the seed times -/

-- A continuous source, positive after time `0`, with divergent cumulative intensity.
private structure GoodSource (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ t, 0 < t → 0 < f t
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  div : Tendsto (fun t ↦ ∫ s in (0)..t, f s) atTop atTop

private noncomputable def invCum (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ a ≤ ∫ s in (0)..t, f s}

private lemma seedTime_eq_invCum (f : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    seedTime f e k = invCum f (PoissonProcess.arrivalTime gap (k + 1) e) := rfl

namespace GoodSource

variable {f : ℝ → ℝ}

private lemma hasDerivAt_cum (hf : GoodSource f) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0)..t, f s) (f t) t :=
  (hf.cont.integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma continuous_cum (hf : GoodSource f) : Continuous (fun t ↦ ∫ s in (0)..t, f s) :=
  continuous_iff_continuousAt.2 fun t ↦ (hf.hasDerivAt_cum t).continuousAt

private lemma cum_strictMonoOn (hf : GoodSource f) :
    StrictMonoOn (fun t ↦ ∫ s in (0)..t, f s) (Ici 0) := by
  intro s hs t _ hst
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.cont.intervalIntegrable a b
  have h := intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)
  have hpos : 0 < ∫ x in s..t, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi s t)
      (fun x hx ↦ hf.pos x (lt_of_le_of_lt hs hx.1)) hst
  simp only
  linarith

private lemma cum_monotoneOn (hf : GoodSource f) :
    MonotoneOn (fun t ↦ ∫ s in (0)..t, f s) (Ici 0) :=
  hf.cum_strictMonoOn.monotoneOn

private lemma invCum_nonneg (f : ℝ → ℝ) (a : ℝ) : 0 ≤ invCum f a := by
  unfold invCum
  by_cases h : {t | 0 ≤ t ∧ a ≤ ∫ s in (0)..t, f s}.Nonempty
  · exact le_csInf h (fun _ ht ↦ ht.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

private lemma invCum_le_iff (hf : GoodSource f) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    invCum f a ≤ t ↔ a ≤ ∫ s in (0)..t, f s := by
  let E : Set ℝ := {t | 0 ≤ t ∧ a ≤ ∫ s in (0)..t, f s}
  change sInf E ≤ t ↔ _
  have hclosed : IsClosed E :=
    isClosed_Ici.inter (isClosed_le continuous_const hf.continuous_cum)
  obtain ⟨u, hu0, hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hf.div.eventually_ge_atTop a)).exists
  have hne : E.Nonempty := ⟨u, hu0, hu⟩
  have hbdd : BddBelow E := ⟨0, fun _ hy ↦ hy.1⟩
  constructor
  · intro h
    have hv := hclosed.csInf_mem hne hbdd
    exact hv.2.trans (hf.cum_monotoneOn hv.1 ht h)
  · intro h
    exact csInf_le hbdd ⟨ht, h⟩

private lemma le_cum_invCum (hf : GoodSource f) (a : ℝ) :
    a ≤ ∫ s in (0)..invCum f a, f s :=
  (hf.invCum_le_iff a (invCum_nonneg f a)).1 le_rfl

private lemma cum_invCum (hf : GoodSource f) {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (0)..invCum f a, f s = a := by
  refine le_antisymm ?_ (hf.le_cum_invCum a)
  by_contra! h
  rcases (invCum_nonneg f a).eq_or_lt with h0 | h0
  · rw [← h0, intervalIntegral.integral_same] at h
    exact absurd h (not_lt.2 ha)
  · have hev : ∀ᶠ t in 𝓝 (invCum f a), a < ∫ s in (0)..t, f s :=
      (hf.continuous_cum.tendsto _).eventually (lt_mem_nhds h)
    have hev' : ∀ᶠ t in 𝓝[<] (invCum f a), a < ∫ s in (0)..t, f s := nhdsWithin_le_nhds hev
    obtain ⟨t, ht, htI⟩ := (hev'.and (Ioo_mem_nhdsLT h0)).exists
    have hle := (hf.invCum_le_iff a htI.1.le).2 ht.le
    exact absurd htI.2 (not_lt.2 hle)

private lemma invCum_cum (hf : GoodSource f) {t : ℝ} (ht : 0 ≤ t) :
    invCum f (∫ s in (0)..t, f s) = t := by
  refine le_antisymm ((hf.invCum_le_iff _ ht).2 le_rfl) ?_
  by_contra! h
  have h1 := hf.le_cum_invCum (∫ s in (0)..t, f s)
  have h2 := hf.cum_strictMonoOn (invCum_nonneg f _) (show t ∈ Set.Ici 0 from ht) h
  exact absurd h1 (not_le.2 h2)

private lemma invCum_mono (hf : GoodSource f) : Monotone (invCum f) := by
  intro a a' haa'
  exact (hf.invCum_le_iff a (invCum_nonneg f a')).2 (haa'.trans (hf.le_cum_invCum a'))

private lemma tendsto_invCum (hf : GoodSource f) : Tendsto (invCum f) atTop atTop := by
  refine tendsto_atTop.2 fun T ↦ ?_
  filter_upwards [eventually_gt_atTop (∫ s in (0)..max T 0, f s)] with a ha
  by_contra! h
  have hle := (hf.invCum_le_iff a (le_max_right T 0)).1 (h.le.trans (le_max_left T 0))
  exact absurd ha (not_lt.2 hle)

private lemma image_cum_sub (hf : GoodSource f) {a : ℝ} (ha : 0 ≤ a) :
    (fun t ↦ (∫ s in (0)..t, f s) - a) '' Set.Ioi (invCum f a) = Set.Ioi 0 := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := hf.cum_strictMonoOn (invCum_nonneg f a)
      (show t ∈ Set.Ici 0 from (invCum_nonneg f a).trans ht.out.le) ht
    beta_reduce at h ⊢
    rw [hf.cum_invCum ha] at h
    exact sub_pos.2 h
  · intro hv
    have hv0 : 0 < v := hv
    have hv' : 0 ≤ a + v := by linarith
    have hlt : invCum f a < invCum f (a + v) := by
      by_contra! h
      have hle := hf.cum_monotoneOn (invCum_nonneg f _) (invCum_nonneg f a) h
      beta_reduce at hle
      rw [hf.cum_invCum hv', hf.cum_invCum ha] at hle
      linarith
    exact ⟨invCum f (a + v), hlt, by simp only [hf.cum_invCum hv']; ring⟩

end GoodSource

private lemma measurable_arrivalTime (n : ℕ) : Measurable (PoissonProcess.arrivalTime gap n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

/-! ### The seeding rates of the approximate model -/

private lemma continuous_seedRate (p : Rates) (n : ℕ) (v : ℝ) : Continuous (seedRate p n v) := by
  unfold seedRate
  fun_prop

private lemma seedRate_hyps (p : Rates) (n : ℕ) {v : ℝ} (hv : 0 < v) (hν : 0 < p.ν n) :
    (∀ t, 0 ≤ t → 0 ≤ seedRate p n v t) ∧
    (∀ t, 0 ≤ t → ContinuousWithinAt (seedRate p n v) (Set.Ici t) t) ∧
    (∀ t, 0 < t → ∃ l, Tendsto (seedRate p n v) (𝓝[<] t) (𝓝 l)) ∧
    Tendsto (fun t ↦ seedRate p n v t /
      (t ^ (((maxCount p n - 1 : ℕ) : ℝ)) * exp (runMax p n * t))) atTop (𝓝 (p.ν n * v)) := by
  have hc := continuous_seedRate p n v
  refine ⟨fun t ht ↦ by unfold seedRate; positivity, fun t _ ↦ hc.continuousWithinAt,
    fun t _ ↦ ⟨_, hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_natCast]
  unfold seedRate
  have : 0 < t ^ (maxCount p n - 1) * exp (runMax p n * t) := by positivity
  field_simp

private lemma goodSource_seedRate (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) {v : ℝ} (hv : 0 < v)
    (hν : 0 < p.ν n) : GoodSource (seedRate p n v) := by
  obtain ⟨hf0, hfr, hfl, hlim⟩ := seedRate_hyps p n hv hν
  refine ⟨continuous_seedRate p n v, fun t ht ↦ by unfold seedRate; positivity, hf0, ?_⟩
  exact tendsto_cumulative_atTop (fun a b ha hab ↦ source_intervalIntegrable hfr hfl ha hab)
    (mul_pos hν hv) (runMax_pos p h1 n) (Nat.cast_nonneg _) hlim

private lemma seedTime_seedRate (p : Rates) (n : ℕ) {v : ℝ} (hv : 0 < v) (e : ℕ → ℝ) (k : ℕ) :
    seedTime (seedRate p n v) e k =
      invCum (seedRate p n 1) (PoissonProcess.arrivalTime gap (k + 1) e / v) := by
  unfold seedTime invCum
  congr 1
  ext t
  have hI : ∫ s in (0)..t, seedRate p n v s = v * ∫ s in (0)..t, seedRate p n 1 s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    unfold seedRate
    ring
  simp only [Set.mem_ofPred_eq, hI, div_le_iff₀ hv]
  rw [mul_comm v]

/-! ### Identification of the next amplitude -/
private lemma lintegral_tsum_seed_finite (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ}
    (hν : 0 < p.ν n) (h : runMax p n < netRate p (n + 1)) {v : ℝ} (hv : 0 < v)
    {Y : Steps 1 → ℝ} (hYm : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y)
    (hYi : Integrable Y (exactMeasure (cloneRates (p.α (n + 1)) (p.β (n + 1))) 1)) :
    ∫⁻ ω, ∑' k, ENNReal.ofReal (exp (-(netRate p (n + 1) * seedTime (seedRate p n v) ω.1 k)) *
      Y (ω.2 k)) ∂seeds p n ≠ ⊤ := by
  obtain ⟨hf0, hfr, hfl, hlim⟩ := seedRate_hyps p n hv hν
  have hdiv := (goodSource_seedRate p h1 n hv hν).div
  set l := netRate p (n + 1)
  have hℓ : Measurable (fun t : ℝ ↦ ENNReal.ofReal (exp (-(l * t)))) := by fun_prop
  have hmom := lintegral_tsum_seed_marks (b := p.α (n + 1)) (d := p.β (n + 1)) hf0 hfr hfl hdiv
    hℓ hYm.ennreal_ofReal
  have hG := integrableOn_weighted_source hf0 hfr hfl (Nat.cast_nonneg _) h hlim
  have hfirst : ∫⁻ t in Set.Ici 0, ENNReal.ofReal (seedRate p n v (max t 0)) *
      ENNReal.ofReal (exp (-(l * t))) =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (exp (-(l * t)) * seedRate p n v t) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [max_eq_left (le_of_lt ht), ← ENNReal.ofReal_mul (hf0 _ (le_of_lt ht)), mul_comm]
  have heq : (fun ω : SeedInput ↦ ∑' k, ENNReal.ofReal (exp (-(l *
      seedTime (seedRate p n v) ω.1 k)) * Y (ω.2 k))) =
      fun ω ↦ ∑' k, ENNReal.ofReal (exp (-(l * seedTime (seedRate p n v) ω.1 k))) *
        ENNReal.ofReal (Y (ω.2 k)) := by
    funext ω
    exact tsum_congr fun k ↦ ENNReal.ofReal_mul (exp_pos _).le
  change ∫⁻ ω, _ ∂seedInputMeasure (p.α (n + 1)) (p.β (n + 1)) ≠ ⊤
  rw [heq, hmom, hfirst, ← ofReal_integral_eq_lintegral_ofReal hG
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦
      mul_nonneg (exp_pos _).le (hf0 t (le_of_lt ht)))),
    ← ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ hY0)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top


/-! ### The next amplitude as a jointly measurable limit -/

-- The normalized seeded population of type `n + 1` for a source amplitude `v`.
private noncomputable def nextRatio (p : Rates) (n : ℕ) (v : ℝ) (y : SeedInput) (t : ℝ) : ℝ :=
  seededClones (seedRate p n v) (p.α (n + 1)) (p.β (n + 1)) y t /
    (t ^ (maxCount p (n + 1) - 1) * exp (runMax p (n + 1) * t))

private lemma tendsto_nextRatio_of {p : Rates} {n : ℕ} {v L : ℝ} {y : SeedInput}
    {g : ℝ → ℝ} (hg : Tendsto (fun t ↦ seededClones (seedRate p n v) (p.α (n + 1)) (p.β (n + 1))
      y t / g t) atTop (𝓝 L))
    (hden : ∀ t, 0 < t → g t = t ^ (maxCount p (n + 1) - 1) * exp (runMax p (n + 1) * t)) :
    Tendsto (nextRatio p n v y) atTop (𝓝 L) := by
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [nextRatio, hden t ht]

private lemma ae_nextRatio_slower (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hν : 0 < p.ν n)
    (h : netRate p (n + 1) < runMax p n) :
    ∀ᵐ y ∂seeds p n, ∀ v, 0 < v → Tendsto (nextRatio p n v y) atTop
      (𝓝 (p.ν n * v / (runMax p n - netRate p (n + 1)))) := by
  filter_upwards [seededClones_subcritical (runMax_pos p h1 n)
    (Nat.cast_nonneg (maxCount p n - 1)) (p.α (n + 1)) (p.β (n + 1)) h] with y hy v hv
  obtain ⟨hf0, hfr, hfl, hlim⟩ := seedRate_hyps p n hv hν
  refine tendsto_nextRatio_of (hy _ hf0 hfr hfl _ (mul_pos hν hv) hlim) fun t ht ↦ ?_
  rw [Real.rpow_natCast, maxCount_succ_of_lt p h, runMax_succ, max_eq_left h.le]

private lemma ae_nextRatio_tied (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : 1 ≤ n)
    (hν : 0 < p.ν n) (h : netRate p (n + 1) = runMax p n) :
    ∀ᵐ y ∂seeds p n, ∀ v, 0 < v →
      Tendsto (nextRatio p n v y) atTop (𝓝 (p.ν n * v / maxCount p n)) := by
  have hm := maxCount_pos p hn
  have hr : (((maxCount p n - 1 : ℕ) : ℝ) + 1) = maxCount p n := by
    rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
  filter_upwards [seededClones_critical (runMax_pos p h1 n)
    (Nat.cast_nonneg (maxCount p n - 1)) (p.α (n + 1)) (p.β (n + 1)) h] with y hy v hv
  obtain ⟨hf0, hfr, hfl, hlim⟩ := seedRate_hyps p n hv hν
  have h' := hy _ hf0 hfr hfl _ (mul_pos hν hv) hlim
  rw [hr] at h'
  refine tendsto_nextRatio_of h' fun t ht ↦ ?_
  rw [Real.rpow_natCast, maxCount_succ_of_eq p h, Nat.add_sub_cancel, runMax_succ,
    max_eq_left h.le]

private lemma seed_good_faster (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hν : 0 < p.ν n)
    (h : runMax p n < netRate p (n + 1)) :
    ∃ N : ℝ → SeedInput → ℝ, Measurable (Function.uncurry N) ∧
      ∀ᵐ y ∂seeds p n, ∀ v, 0 < v → 0 < N v y ∧
        Tendsto (nextRatio p n v y) atTop (𝓝 (N v y)) := by
  set b := p.α (n + 1) with hb_def
  set d := p.β (n + 1) with hd_def
  set l := netRate p (n + 1) with hl_def
  have hδ := runMax_pos p h1 n
  have hl0 : 0 < (b : ℝ) - d := hδ.trans h
  obtain ⟨B, hBm, hB0, hBi, hB⟩ := cloneDiscount_envelope hl0
  obtain ⟨W, hWm, hW0, hWi, hWmean, hW⟩ := cloneDiscount_limit hl0 hBi hB
  have hp := clone_path_limit hl0 hW hB
  have hf1 := goodSource_seedRate p h1 n one_pos hν
  let N : ℝ → SeedInput → ℝ := fun v y ↦ ∑' k, exp (-(l * invCum (seedRate p n 1)
    (PoissonProcess.arrivalTime gap (k + 1) y.1 / v))) * W (y.2 k)
  have hNeq (v : ℝ) (hv : 0 < v) (y : SeedInput) :
      N v y = ∑' k, exp (-(l * seedTime (seedRate p n v) y.1 k)) * W (y.2 k) := by
    simp only [N, seedTime_seedRate p n hv]
  refine ⟨N, ?_, ?_⟩
  · have hL := hf1.invCum_mono.measurable
    have hterm (k : ℕ) : Measurable (fun q : ℝ × SeedInput ↦ exp (-(l * invCum (seedRate p n 1)
        (PoissonProcess.arrivalTime gap (k + 1) q.2.1 / q.1))) * W (q.2.2 k)) := by
      have hA : Measurable (fun q : ℝ × SeedInput ↦
          PoissonProcess.arrivalTime gap (k + 1) q.2.1 / q.1) :=
        ((measurable_arrivalTime (k + 1)).comp (measurable_fst.comp measurable_snd)).div
          measurable_fst
      exact ((hL.comp hA).const_mul l).neg.exp.mul
        (hWm.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
    have heq : Function.uncurry N = fun q : ℝ × SeedInput ↦ (∑' k, ENNReal.ofReal
        (exp (-(l * invCum (seedRate p n 1) (PoissonProcess.arrivalTime gap (k + 1) q.2.1 / q.1))) *
          W (q.2.2 k))).toReal := by
      funext q
      rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      exact tsum_congr fun k ↦ (ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (hW0 _))).symm
    rw [heq]
    exact (Measurable.tsum fun k ↦ (hterm k).ennreal_ofReal).ennreal_toReal
  · have hsumm (m : ℕ) : ∀ᵐ y ∂seeds p n, ∑' k, ENNReal.ofReal (exp (-(l *
        seedTime (seedRate p n (m + 1)) y.1 k)) * B (y.2 k)) ≠ ⊤ := by
      have hv : (0 : ℝ) < m + 1 := by positivity
      obtain ⟨hf0, hfr, hfl, -⟩ := seedRate_hyps p n hv hν
      have hdiv := (goodSource_seedRate p h1 n hv hν).div
      have hT k := measurable_seedTime (fun a b ha hab ↦ source_intervalIntegrable hfr hfl ha hab)
        hf0 hdiv k
      have hm : Measurable (fun y : SeedInput ↦ ∑' k, ENNReal.ofReal (exp (-(l *
          seedTime (seedRate p n (m + 1)) y.1 k)) * B (y.2 k))) :=
        Measurable.tsum fun k ↦ ((((hT k).comp measurable_fst).const_mul l).neg.exp.mul
          (hBm.comp ((measurable_pi_apply k).comp measurable_snd))).ennreal_ofReal
      filter_upwards [ae_lt_top hm (lintegral_tsum_seed_finite p h1 hν h hv hBm hB0 hBi)] with y hy
      exact hy.ne
    filter_upwards [ae_all_iff.2 hsumm, ae_clone_sequence hp,
      ae_exists_positive_clone hWm hW0 hWi hWmean, ae_good_seeds b d] with y hsy hpy hposy hgood
    intro v hv
    obtain ⟨he, -, -⟩ := hgood
    obtain ⟨m, hm⟩ := exists_nat_ge v
    have hm1 : v ≤ (m : ℝ) + 1 := by linarith
    have hT (k : ℕ) : seedTime (seedRate p n (m + 1)) y.1 k ≤
        seedTime (seedRate p n v) y.1 k := by
      rw [seedTime_seedRate p n hv, seedTime_seedRate p n (by positivity)]
      apply hf1.invCum_mono
      exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ (he i).le) hv hm1
    have hsumB : Summable (fun k ↦ exp (-(l * seedTime (seedRate p n v) y.1 k)) * B (y.2 k)) := by
      have hs := (ENNReal.summable_toReal (hsy m)).congr fun k ↦
        ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (hB0 _))
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (exp_pos _).le (hB0 _))
        (fun k ↦ ?_) hs
      refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hB0 _)
      have := hT k
      have : 0 < l := hl0
      nlinarith
    have hWB (k : ℕ) : W (y.2 k) ≤ B (y.2 k) :=
      le_of_tendsto (hpy k).1 ((eventually_ge_atTop 0).mono fun t ht ↦ (hpy k).2 t ht)
    have hsumW : Summable (fun k ↦ exp (-(l * seedTime (seedRate p n v) y.1 k)) * W (y.2 k)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (exp_pos _).le (hW0 _))
        (fun k ↦ mul_le_mul_of_nonneg_left (hWB k) (exp_pos _).le) hsumB
    obtain ⟨hf0, hfr, hfl, -⟩ := seedRate_hyps p n hv hν
    have hconv := tendsto_seededClones_of_summable_bounds
      (fun a b ha hab ↦ source_intervalIntegrable hfr hfl ha hab) hf0
      (goodSource_seedRate p h1 n hv hν).div l (fun k ↦ W (y.2 k)) (fun k ↦ B (y.2 k))
      (fun k ↦ (hpy k).1) (fun k ↦ (hpy k).2) hsumB
    rw [hNeq v hv]
    refine ⟨?_, tendsto_nextRatio_of hconv fun t _ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hposy
      exact hsumW.tsum_pos (fun j ↦ mul_nonneg (exp_pos _).le (hW0 _)) k
        (mul_pos (exp_pos _) hk)
    · rw [maxCount_succ_of_gt p h, Nat.sub_self, pow_zero, one_mul, runMax_succ,
        max_eq_right h.le]

private lemma seed_good (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : 1 ≤ n) (hν : 0 < p.ν n) :
    ∃ N : ℝ → SeedInput → ℝ, Measurable (Function.uncurry N) ∧
      ∀ᵐ y ∂seeds p n, ∀ v, 0 < v → 0 < N v y ∧
        Tendsto (nextRatio p n v y) atTop (𝓝 (N v y)) := by
  have hm := maxCount_pos p hn
  rcases lt_trichotomy (netRate p (n + 1)) (runMax p n) with h | h | h
  · have hc : 0 < runMax p n - netRate p (n + 1) := sub_pos.2 h
    refine ⟨fun v _ ↦ p.ν n * max v 0 / (runMax p n - netRate p (n + 1)),
      (measurable_const.mul (measurable_fst.max measurable_const)).div_const _, ?_⟩
    filter_upwards [ae_nextRatio_slower p h1 hν h] with y hy v hv
    rw [max_eq_left hv.le]
    exact ⟨by positivity, hy v hv⟩
  · have hc : (0 : ℝ) < maxCount p n := by exact_mod_cast hm
    refine ⟨fun v _ ↦ p.ν n * max v 0 / maxCount p n,
      (measurable_const.mul (measurable_fst.max measurable_const)).div_const _, ?_⟩
    filter_upwards [ae_nextRatio_tied p h1 hn hν h] with y hy v hv
    rw [max_eq_left hv.le]
    exact ⟨by positivity, hy v hv⟩
  · exact seed_good_faster p h1 hν h

set_option synthInstance.maxSize 512 in
private lemma measurable_coord (k : ℕ) : Measurable (fun ω : ApproxInput ↦ ω.2 k) :=
  (measurable_pi_apply k).comp measurable_snd

set_option synthInstance.maxSize 512 in
private lemma map_coord (p : Rates) (h1 : p.β 1 < p.α 1) (k : ℕ) :
    (approxMeasure p).map (fun ω : ApproxInput ↦ ω.2 k) = seeds p k := by
  have hnet := netRate_one_pos p h1
  have := isProbabilityMeasure_expMeasure (div_pos hnet (alpha_pos_of_netRate_pos p hnet))
  rw [show (fun ω : ApproxInput ↦ ω.2 k) = (fun Y : ℕ → SeedInput ↦ Y k) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_snd, approxMeasure,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

set_option synthInstance.maxSize 512 in
private lemma amplitude_model (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) (hn : 1 ≤ n)
    (hν : ∀ i, 1 ≤ i → i < n → 0 < p.ν i) :
    ∃ V : ApproxInput → ℝ, Measurable V ∧
      ∀ᵐ ω ∂approxMeasure p, approxAmplitude p n ω = V ω ∧ 0 < V ω ∧
        Tendsto (fun t : ℝ ↦ approxCount p n ω t / (t ^ (maxCount p n - 1) *
          exp (runMax p n * t))) atTop (𝓝 (V ω)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun ω ↦ ω.1, measurable_fst, ?_⟩
    filter_upwards [initial_pos p h1] with ω hω
    have hc : maxCount p 1 = 1 := by simp [maxCount, runMax_one, Finset.filter_singleton]
    refine ⟨by simp [approxAmplitude], hω, ?_⟩
    simp [approxCount, hc, runMax_one, exp_ne_zero]
  | succ k hk ih =>
    obtain ⟨V, hVm, hVae⟩ := ih (fun i hi hik ↦ hν i hi (by omega))
    obtain ⟨N, hNm, hNae⟩ := seed_good p h1 hk (hν k hk (by omega))
    refine ⟨fun ω ↦ N (V ω) (ω.2 k), hNm.comp (hVm.prodMk (measurable_coord k)), ?_⟩
    have hcoord : ∀ᵐ ω ∂approxMeasure p, ∀ v, 0 < v → 0 < N v (ω.2 k) ∧
        Tendsto (nextRatio p k v (ω.2 k)) atTop (𝓝 (N v (ω.2 k))) := by
      refine ae_of_ae_map (p := fun y ↦ ∀ v, 0 < v → 0 < N v y ∧
        Tendsto (nextRatio p k v y) atTop (𝓝 (N v y))) (measurable_coord k).aemeasurable ?_
      rw [map_coord p h1 k]
      exact hNae
    filter_upwards [hVae, hcoord] with ω hω hc
    obtain ⟨hNpos, hlim⟩ := hc (V ω) hω.2.1
    have hlim' : Tendsto (nextRatio p k (approxAmplitude p k ω) (ω.2 k)) atTop
        (𝓝 (N (V ω) (ω.2 k))) := by
      rw [hω.1]
      exact hlim
    refine ⟨?_, hNpos, ?_⟩
    · rw [approxAmplitude, ite_eq_right (show k ≠ 0 by omega)]
      exact hlim'.limUnder_eq
    · refine hlim'.congr fun t ↦ ?_
      rw [nextRatio, approxCount, ite_eq_right (show ¬(k + 1 ≤ 1) by omega), Nat.add_sub_cancel]

end Helpers

/-- **Almost sure limits in the approximate model.** For rates with `β_1 < α_1`, `n ≥ 1` and
`ν_i > 0` for `1 ≤ i < n`, almost surely under `approxMeasure p`, `0 < V*_n` and
`Z*_n(t) / (t^{r_n - 1} e^{δ_n t}) → V*_n` as `t → ∞`, with `Z*_n = approxCount p n` and
`V*_n = approxAmplitude p n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 2. -/
public theorem ae_tendsto_approxCount (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ)
    (hn : 1 ≤ n) (hν : ∀ i, 1 ≤ i → i < n → 0 < p.ν i) :
    ∀ᵐ ω ∂approxMeasure p, 0 < approxAmplitude p n ω ∧
      Tendsto (fun t : ℝ => approxCount p n ω t / (t ^ (maxCount p n - 1) *
        exp (runMax p n * t))) atTop (𝓝 (approxAmplitude p n ω))
    := by
  obtain ⟨V, -, hV⟩ := amplitude_model p h1 n hn hν
  filter_upwards [hV] with ω hω
  rw [hω.1]
  exact hω.2

end WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
