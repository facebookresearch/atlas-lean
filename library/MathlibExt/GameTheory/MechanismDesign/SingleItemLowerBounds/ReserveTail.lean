/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue
import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveBenchmark

@[expose] public section

/-! # Uniform bounds on anonymous-reserve revenue from finitely many tail bounds

For independent value laws, the second-price auction with a common reserve `r ≥ 0` collects
`reserveReceipt r b`, which is `max r (secondHighestBid b)` when `highestBid b ≥ r` and `0`
otherwise (`reserveReceipt_eq_ite`). Let the second-highest value be almost surely at most the
last point `a K` of a nondecreasing grid `0 ≤ a 0 ≤ ⋯ ≤ a K`. This file turns bounds on the
probability that the highest value reaches each grid point and on the probability that the
second-highest value strictly exceeds it into a bound on the expected revenue at every reserve
`0 ≤ r ≤ a K`; above the almost sure bound the reserve auction earns what the same posted price
earns. It also relates the Bochner integral of the receipt to the extended benchmark
`anonymousReserveBenchmark`.

* `ae_forall_mem_of_ae`: coordinatewise almost sure membership under a product law.
* `secondHighestBid_le_of_forall_ne`: all bids but one at most `t ≥ 0` force
  `secondHighestBid ≤ t`.
* `integrable_reserveReceipt_of_secondHighestBid_le`: integrability under an almost sure bound
  on the second-highest value (no finite anonymous-pricing benchmark is assumed).
* `integral_reserveReceipt_of_secondHighestBid_le`: for `0 < r` at or above that bound the
  reserve auction earns `r * (1 - ∏ i, Pr[v_i < r])`, the revenue of the posted price `r`.
* `max_le_grid_sum`: the discrete layer cake behind the grid bound.
* `reserveRevenue_le_of_grid`: the grid bound at every reserve `0 ≤ r ≤ a K`.
* `anonymousReserveBenchmark_le_ofReal`: under the almost sure bound, a real bound on the
  integrals at all reserves `r ≥ 0` bounds `anonymousReserveBenchmark`. The almost sure bound
  cannot be dropped: without it the receipt can fail to be integrable, its Bochner integral is
  then `0`, and the benchmark can be infinite.
* `ofReal_integral_reserveReceipt_le_benchmark`: every reserve `r ≥ 0` gives a lower bound on
  `anonymousReserveBenchmark`, with no integrability hypothesis.
* `anonymousPricingBenchmark_le_anonymousReserveBenchmark`: `AP ≤ AR` for all marginal
  measures, with no integrability or probability hypothesis.
* `sequentialPostedPriceRevenue_one_eq`: the revenue formula of offers in index order.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §2 and Lemma 7 of the author version,
arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Product laws -/

/-- For probability laws `μ i` and sets `s i`, if `x ∈ s i` for `μ i`-almost every `x`, then
`b i ∈ s i` for every `i`, for `Measure.pi μ`-almost every profile `b`. -/
theorem ae_forall_mem_of_ae {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {s : ι → Set ℝ} (h : ∀ i, ∀ᵐ x ∂μ i, x ∈ s i) :
    ∀ᵐ b ∂Measure.pi μ, ∀ i, b i ∈ s i :=
  Filter.eventually_all.2 fun i => Measure.tendsto_eval_ae_ae.eventually (h i)

/-! ## The second-highest bid -/

/-- If every bid but the one of bidder `i` is at most `t ≥ 0`, so is the second-highest bid. -/
theorem secondHighestBid_le_of_forall_ne {ι : Type*} [Fintype ι] {b : ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (i : ι) (h : ∀ j, j ≠ i → b j ≤ t) : secondHighestBid b ≤ t := by
  by_contra hlt
  obtain ⟨j, k, hjk, hj, hk⟩ := (lt_secondHighestBid_iff ht).1 (not_le.1 hlt)
  by_cases hji : j = i
  · exact absurd (h k fun hki => hjk (hji.trans hki.symm)) (not_le.2 hk)
  · exact absurd (h j hji) (not_le.2 hj)

/-! ## Offers in index order -/

/-- **Revenue of offers in index order.** For probability laws `μ i` and prices `p`, offering
`p i` to the bidders in index order (the order `σ = 1`) earns
`∑ i, p i * (Pr[v_i ≥ p i] * ∏_{j < i} Pr[v_j < p j])`. -/
theorem sequentialPostedPriceRevenue_one_eq {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : Fin n → ℝ) :
    sequentialPostedPriceRevenue μ 1 p =
      ∑ i, p i * ((μ i).real (Ici (p i)) * ∏ j, if j < i then (μ j).real (Iio (p j)) else 1) := by
  classical
  rw [sequentialPostedPriceRevenue_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Finset.prod_filter]
  rfl

/-! ## Reserve revenue -/

section Reserve

variable {n : ℕ} [Nonempty (Fin n)]

/-- For probability laws, a reserve `r ≥ 0` and `secondHighestBid ≤ c` almost surely, the
receipt of the reserve auction is integrable. -/
theorem integrable_reserveReceipt_of_secondHighestBid_le (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ}
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ c) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (reserveReceipt r) (Measure.pi μ) := by
  refine (integrable_const (max r c)).mono' (measurable_reserveReceipt hr).aestronglyMeasurable ?_
  filter_upwards [htop] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (reserveReceipt_nonneg hr b), reserveReceipt_eq_ite hr]
  split_ifs
  · exact max_le_max le_rfl hb
  · exact hr.trans (le_max_left _ _)

/-- **Above the range of the second-highest value the reserve auction is a posted price.** For
probability laws, if `secondHighestBid ≤ c` almost surely and `0 < r` with `c ≤ r`, the reserve
auction earns `r * (1 - ∏ i, Pr[v_i < r])`, which is `r` times the probability that some value
is at least `r`. -/
theorem integral_reserveReceipt_of_secondHighestBid_le (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ}
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ c) {r : ℝ} (hr : 0 < r) (hcr : c ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi μ = r * (1 - ∏ i, (μ i).real (Iio r)) := by
  rw [← expectedAnonymousRevenue_eq]
  refine integral_congr_ae ?_
  filter_upwards [htop] with b hb
  rw [reserveReceipt_eq_ite hr.le, anonymousReceipt_eq_ite hr.le]
  split_ifs
  · exact max_eq_left (hb.trans hcr)
  · rfl

/-- **Discrete layer cake.** Let `k ≤ K`, let the grid be nondecreasing up to `K`
(`a m ≤ a (m + 1)` for `m < K`), and let `x ≤ a K`. Then
`max (a k) x ≤ a k + ∑_{k ≤ m < K} (a (m + 1) - a m) * [a m < x]`, where `[a m < x]` is `1` if
`a m < x` and `0` otherwise. -/
theorem max_le_grid_sum (a : ℕ → ℝ) {k K : ℕ} (hkK : k ≤ K)
    (ha : ∀ m, m < K → a m ≤ a (m + 1)) {x : ℝ} (hx : x ≤ a K) :
    max (a k) x ≤ a k + ∑ m ∈ Finset.Ico k K, (a (m + 1) - a m) * (if a m < x then 1 else 0) := by
  induction K, hkK using Nat.le_induction generalizing x with
  | base => simp [hx]
  | succ K hkK ih =>
    have hstep : 0 ≤ a (K + 1) - a K := sub_nonneg.mpr (ha K (Nat.lt_succ_self K))
    rw [Finset.sum_Ico_succ_top hkK]
    by_cases hxK : x ≤ a K
    · have := ih (fun m hm => ha m (Nat.lt_succ_of_lt hm)) hxK
      have : 0 ≤ (a (K + 1) - a K) * (if a K < x then 1 else 0) := by
        split_ifs <;> simp [hstep]
      linarith
    · rw [not_le] at hxK
      have h1 := ih (fun m hm => ha m (Nat.lt_succ_of_lt hm)) (x := a K) le_rfl
      have hmono : ∑ m ∈ Finset.Ico k K, (a (m + 1) - a m) * (if a m < a K then 1 else 0) ≤
          ∑ m ∈ Finset.Ico k K, (a (m + 1) - a m) * (if a m < x then 1 else 0) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m < K := (Finset.mem_Ico.mp hm).2
        have hs : 0 ≤ a (m + 1) - a m := sub_nonneg.mpr (ha m (Nat.lt_succ_of_lt hm'))
        by_cases h : a m < a K
        · simp [h, h.trans hxK]
        · split_ifs <;> simp [hs]
      rw [ite_eq_left hxK, mul_one]
      have h2 : max (a k) x ≤ max (a k) (a K) + (a (K + 1) - a K) :=
        max_le (by linarith [le_max_left (a k) (a K)])
          (by linarith [le_max_right (a k) (a K)])
      linarith

/-- A grid that starts at a nonnegative point and is nondecreasing up to `K` is nonnegative up
to `K`. -/
private theorem grid_nonneg (a : ℕ → ℝ) {K : ℕ} (ha0 : 0 ≤ a 0)
    (ha : ∀ m, m < K → a m ≤ a (m + 1)) :
    ∀ m, m ≤ K → 0 ≤ a m := by
  intro m hm
  induction m with
  | zero => exact ha0
  | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (ha m hm)

/-- **Uniform reserve-revenue bound from a grid.** Let the values have probability laws `μ i`,
let `K > 0` and let `0 ≤ a 0 ≤ a 1 ≤ ⋯ ≤ a K` be a grid. Suppose that
* the second-highest value is almost surely at most `a K`;
* `D k` bounds the probability that the highest value is at least `a k`, for `k < K`, and
  `1 ≤ D 0`;
* `C m` bounds the probability that the second-highest value is strictly greater than `a m`, for
  `m < K`;
* every cell bound `a (k + 1) * D k + ∑_{k < m < K} (a (m + 1) - a m) * C m`, for `k < K`, is at
  most `A`.

Then the reserve auction earns at most `A` at every reserve `0 ≤ r ≤ a K`. For reserves above
`a K`, `integral_reserveReceipt_of_secondHighestBid_le` gives the revenue exactly. -/
theorem reserveRevenue_le_of_grid (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ℕ → ℝ) (K : ℕ) (hK : 0 < K) (ha0 : 0 ≤ a 0) (ha : ∀ m, m < K → a m ≤ a (m + 1))
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ a K)
    (D C : ℕ → ℝ) (hD0 : 1 ≤ D 0)
    (hD : ∀ k, k < K → (Measure.pi μ).real {b | a k ≤ highestBid b} ≤ D k)
    (hC : ∀ m, m < K → (Measure.pi μ).real {b | a m < secondHighestBid b} ≤ C m)
    {A : ℝ} (hA : ∀ k, k < K →
      a (k + 1) * D k + ∑ m ∈ Finset.Ico (k + 1) K, (a (m + 1) - a m) * C m ≤ A)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a K) :
    ∫ b, reserveReceipt r b ∂Measure.pi μ ≤ A := by
  classical
  have hex : ∃ k, r ≤ a (k + 1) := ⟨K - 1, by rwa [Nat.sub_add_cancel hK]⟩
  set k := Nat.find hex with hkdef
  have hk1 : r ≤ a (k + 1) := Nat.find_spec hex
  have hkK : k < K := by
    have : k ≤ K - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hK])
    omega
  have hgrid0 := grid_nonneg a ha0 ha
  set E : Set (Fin n → ℝ) := {b | r ≤ highestBid b} with hE
  have hEm : MeasurableSet E := measurableSet_le measurable_const measurable_highestBid
  have hPm : ∀ m, MeasurableSet {b : Fin n → ℝ | a m < secondHighestBid b} := fun m =>
    measurableSet_lt measurable_const measurable_secondHighestBid
  set g : (Fin n → ℝ) → ℝ := fun b => E.indicator (fun _ => a (k + 1)) b +
      ∑ m ∈ Finset.Ico (k + 1) K,
        {b | a m < secondHighestBid b}.indicator (fun _ => a (m + 1) - a m) b with hg
  have hle : ∀ᵐ b ∂Measure.pi μ, reserveReceipt r b ≤ g b := by
    filter_upwards [htop] with b hb
    rw [reserveReceipt_eq_ite hr0]
    have hsum : ∀ m ∈ Finset.Ico (k + 1) K,
        {b | a m < secondHighestBid b}.indicator (fun _ => a (m + 1) - a m) b =
          (a (m + 1) - a m) * (if a m < secondHighestBid b then 1 else 0) := by
      intro m _
      by_cases h : a m < secondHighestBid b
      · simp [h]
      · simp [h]
    simp only [hg, Finset.sum_congr rfl hsum]
    have hgrid := max_le_grid_sum a (k := k + 1) (by omega) ha hb
    split_ifs with h
    · rw [indicator_of_mem (show b ∈ E from h)]
      exact (max_le_max_right _ hk1).trans hgrid
    · rw [indicator_of_notMem (show b ∉ E from h), zero_add]
      refine Finset.sum_nonneg fun m hm => ?_
      have hs : 0 ≤ a (m + 1) - a m := sub_nonneg.mpr (ha m (Finset.mem_Ico.mp hm).2)
      split_ifs <;> simp [hs]
  have hgint : Integrable g (Measure.pi μ) :=
    ((integrable_const _).indicator hEm).add
      (integrable_finsetSum _ fun m _ => (integrable_const _).indicator (hPm m))
  have hint : ∫ b, g b ∂Measure.pi μ = a (k + 1) * (Measure.pi μ).real E +
      ∑ m ∈ Finset.Ico (k + 1) K, (a (m + 1) - a m) * (Measure.pi μ).real
        {b | a m < secondHighestBid b} := by
    rw [hg, integral_add ((integrable_const _).indicator hEm)
      (integrable_finsetSum _ fun m _ => (integrable_const _).indicator (hPm m)),
      integral_indicator_const _ hEm, integral_finsetSum _ fun m _ =>
        (integrable_const _).indicator (hPm m)]
    simp only [smul_eq_mul, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_indicator_const _ (hPm m), smul_eq_mul, mul_comm]
  have hPE : (Measure.pi μ).real E ≤ D k := by
    by_cases hk0 : k = 0
    · rw [hk0]
      exact measureReal_le_one.trans hD0
    · have hlt : a k < r := by
        have := Nat.find_min hex (show k - 1 < k by omega)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
        exact lt_of_not_ge this
      refine (measureReal_mono ?_).trans (hD k hkK)
      intro b hb
      exact hlt.le.trans hb
  calc ∫ b, reserveReceipt r b ∂Measure.pi μ ≤ ∫ b, g b ∂Measure.pi μ :=
        integral_mono_ae (integrable_reserveReceipt_of_secondHighestBid_le μ htop hr0) hgint hle
    _ = _ := hint
    _ ≤ a (k + 1) * D k + ∑ m ∈ Finset.Ico (k + 1) K, (a (m + 1) - a m) * C m := by
        gcongr with m hm
        · exact hgrid0 (k + 1) (by omega)
        · exact sub_nonneg.mpr (ha m (Finset.mem_Ico.mp hm).2)
        · exact hC m (Finset.mem_Ico.mp hm).2
    _ ≤ A := hA k hkK

/-! ## The extended benchmark -/

/-- For probability laws with `secondHighestBid ≤ c` almost surely, the extended reserve revenue
at every reserve `r ≥ 0` is the Bochner integral of the receipt. -/
theorem anonymousReserveRevenue_eq_ofReal_integral (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ}
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ c) {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ r = ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_reserveReceipt_of_secondHighestBid_le μ htop hr)
    (Filter.Eventually.of_forall (reserveReceipt_nonneg hr))).symm

/-- For probability laws with `secondHighestBid ≤ c` almost surely, a real bound `A` on the
integral of the receipt at every reserve `r ≥ 0` bounds the anonymous reserve benchmark by `A`.
The almost sure bound is needed: for two independent values with `Pr[v > t] = t^(-1/2)` for
`t ≥ 1`, the receipt is never integrable, so every integral is `0`, while the benchmark is
infinite. -/
theorem anonymousReserveBenchmark_le_ofReal (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ}
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ c) {A : ℝ}
    (hA : ∀ r, 0 ≤ r → ∫ b, reserveReceipt r b ∂Measure.pi μ ≤ A) :
    anonymousReserveBenchmark μ ≤ ENNReal.ofReal A :=
  iSup₂_le fun r hr => by
    rw [anonymousReserveRevenue_eq_ofReal_integral μ htop hr]
    exact ENNReal.ofReal_le_ofReal (hA r hr)

/-- For every reserve `r ≥ 0` and all marginal measures, the Bochner integral of the receipt is
at most the anonymous reserve benchmark. No integrability hypothesis is needed: when the receipt
is not integrable the integral is `0`. -/
theorem ofReal_integral_reserveReceipt_le_benchmark (μ : Fin n → Measure ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi μ) ≤ anonymousReserveBenchmark μ := by
  refine le_trans ?_ (anonymousReserveRevenue_le_benchmark μ hr)
  calc ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi μ)
      ≤ ‖∫ b, reserveReceipt r b ∂Measure.pi μ‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ b, ‖reserveReceipt r b‖ₑ ∂Measure.pi μ := eNorm_integral_le_lintegral_eNorm _
    _ = anonymousReserveRevenue μ r := by
        unfold anonymousReserveRevenue
        refine lintegral_congr fun b => ?_
        rw [Real.eNorm_of_nonneg (reserveReceipt_nonneg hr b)]

/-- **Anonymous pricing earns at most the anonymous reserve**, for all marginal measures and at
least one bidder: at a price `p ≥ 0`, the receipt of the posted price is at most that of the
reserve auction with reserve `p` at every profile
(`PersonalizedReserve.anonymousReceipt_le_reserveReceipt`), and the extended reserve revenue is a
lower Lebesgue integral, so no integrability or probability hypothesis is needed. -/
theorem anonymousPricingBenchmark_le_anonymousReserveBenchmark (μ : Fin n → Measure ℝ) :
    anonymousPricingBenchmark μ ≤ anonymousReserveBenchmark μ := by
  refine (anonymousPricingBenchmark_le_iff μ).mpr fun p hp => ?_
  refine le_trans ?_ (anonymousReserveRevenue_le_benchmark μ hp)
  have hnn : ∀ b : Fin n → ℝ, 0 ≤ anonymousReceipt p b := fun b => by
    rw [anonymousReceipt_eq_ite hp]; split_ifs <;> simp [hp]
  calc ENNReal.ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ)
      ≤ ‖∫ v, anonymousReceipt p v ∂Measure.pi μ‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ v, ‖anonymousReceipt p v‖ₑ ∂Measure.pi μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ anonymousReserveRevenue μ p := by
        unfold anonymousReserveRevenue
        refine lintegral_mono fun b => ?_
        rw [Real.eNorm_of_nonneg (hnn b)]
        exact ENNReal.ofReal_le_ofReal (PersonalizedReserve.anonymousReceipt_le_reserveReceipt hp b)

end Reserve

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
