/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveBenchmark
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveBenchmarkBridge
import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Reserve auctions for arbitrary regular value laws

Finitely many bidders have independent values with probability laws `ν i` on `[0, ∞)`. The only
shape condition is raw regularity, `SingleItemPricing.IsRegular` (concavity of
`q ↦ q * quantilePrice (ν i) q` on `(0, 1]`); no density is assumed, and a regular law may have
atoms, unbounded support or an infinite mean (the tests give examples of each). Not every law with
such features is regular.

* A regular law has an equal-revenue-dominated tail: `p * P(v ≥ p) ≤ 2 R(1/2)` for every price
  (`mul_acceptProb_le_two_mul_revenueCurve_half`).
* With nonnegative reserves the eager receipt is at most the sum of the reserves of the bidders
  that clear them plus the sum of `min(vᵢ, vⱼ)` over ordered pairs `i ≠ j`
  (`sum_eagerReserve_pay_le_split`). For independent values and distinct coordinates `i ≠ j`,
  `E[min(vᵢ, vⱼ)]` is finite (`lintegral_min_lt_top`). Hence the extended number
  `eagerReceiptBound` is finite (`eagerReceiptBound_lt_top`) and bounds the expected receipt of
  every eager auction with nonnegative reserves (`lintegral_sum_eagerReserve_pay_le`), even when
  every value has an infinite mean.
* So the integrated revenues `eagerReserveRevenue` are expected revenues, and the reserve
  benchmarks `anonymousReserveBenchmark` and `personalizedReserveBenchmark` are genuine least
  upper bounds (`isLUB_anonymousReserveBenchmark_of_isRegular`,
  `isLUB_personalizedReserveBenchmark_of_isRegular`), with no finite-mean hypothesis.
* The extended anonymous-reserve benchmark `SingleItemPricing.anonymousReserveBenchmark` (an
  `ℝ≥0∞` supremum) is finite for regular laws, by the same receipt bound
  (`SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular`). By the existing bridge
  `ofReal_anonymousReserveBenchmark_pi`, the real benchmark, read in `ℝ≥0∞`, is then the extended
  one (`ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular`).
* With the general bound `OPT ≤ 4 · AP` of `SingleItemPricing` and
  `SingleItemPricing.anonymousPricingBenchmark_le_anonymousReserveBenchmark`, every mechanism of
  the general class (measurable, ex post feasible allocations; integrable payments; interim
  incentive compatible for all types and reports in `[0, ∞)`; interim individually rational at
  type `0`) earns at most four times the anonymous-reserve benchmark: the extended one, by
  `ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular` in
  `SingleItemPricing`, or the real one, by
  `integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular`. Hartline and
  Roughgarden's Theorem 5.1 (§5: single item, independent regular densities; some anonymous
  reserve is a 4-approximation, derived from their Theorem 4.4) has the same constant; ours is a
  benchmark form proved through anonymous pricing, for raw-regular laws outside their density
  setting (§2), and is not their theorem. Their mechanisms are ex post incentive compatible and
  individually rational with nonnegative payments (§2); the class here is Bayesian, and payments
  may take either sign.
* Integrability conventions are those of `SingleItemPricing`: payments are jointly Bochner
  integrable, and the interim rules in the incentive constraints are Bochner integrals of report
  slices, `0` by convention at a report whose payment slice is not integrable. The `…_of_slices`
  corollaries add `HasIntegrableReportSlices … (fun _ => Ici 0)`, under which the interim
  payment is a genuine expectation at every report `s ≥ 0`.
* For point-mass laws, Vickrey with reserves equal to the values extracts the whole surplus
  (`integral_sum_payment_le_eagerReserveRevenue_dirac`).

## References

* J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", *Proceedings of the
  10th ACM Conference on Electronic Commerce (EC 2009)*, pp. 225–234, §§2, 5.
* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), §§2–4.
-/

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing (IsRegular revenueCurve acceptProb
  anonymousReceipt acceptProb_nonneg acceptProb_le_one mul_acceptProb_le_revenueCurve
  revenueCurve_nonneg le_two_mul_half_of_concaveOn)

/-! ### Tails of regular laws -/

/-- **Equal-revenue domination.** For a regular law `μ` on `[0, ∞)` and every real `r`,
`r · μ.real [r, ∞) ≤ 2 R(1/2)`, where `R` is the raw revenue curve of `μ`: a posted price, with
ties sold, earns at most twice the revenue curve at `1/2`. -/
theorem mul_acceptProb_le_two_mul_revenueCurve_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) (r : ℝ) :
    r * acceptProb μ r ≤ 2 * revenueCurve μ (1 / 2) :=
  mul_acceptProb_le_revenueCurve.trans (le_two_mul_half_of_concaveOn
    (SingleItemPricing.IsRegular.concaveOn_Icc h0 hreg) (fun _ hx => revenueCurve_nonneg h0 hx)
    ⟨acceptProb_nonneg r, acceptProb_le_one r⟩)

/-! ### A pointwise bound on the receipt -/

variable {n : ℕ} [Nonempty (Fin n)]

/-- **Receipt split.** With nonnegative reserves `r` and values `t`, the eager receipt is at most
`∑ i, (if r i ≤ t i then r i else 0) + ∑ i, ∑ j ≠ i, min (t i) (t j)`: the sum of the reserves of
all bidders that clear them, plus the sum of pairwise minima over ordered pairs of distinct
bidders. (In the proof, the first sum dominates the winner's reserve and the second the Vickrey
price of the surviving bids.) -/
theorem sum_eagerReserve_pay_le_split {r : Fin n → ℝ} (hr : 0 ≤ r) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    ∑ i, (eagerReserve n r).pay t i ≤
      ∑ i, (if r i ≤ t i then r i else 0) + ∑ i, ∑ j ∈ Finset.univ.erase i, min (t i) (t j) := by
  have hite : ∀ i, 0 ≤ (if r i ≤ t i then r i else 0) := fun i => by
    split
    · exact hr i
    · exact le_rfl
  have hmin : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, min (t i) (t j) :=
    fun i => Finset.sum_nonneg fun j _ => le_min (ht i) (ht j)
  rw [revenue_eq]
  split
  · next h =>
    set w := eagerWinner r t with hwdef
    have hw := eagerWinner_survives hr h
    have hX : vickreyPrice (filteredBid r t) ≤ ∑ j ∈ Finset.univ.erase w, min (t w) (t j) := by
      refine vickreyPrice_le_of_forall (hmin w) fun j hj => ?_
      change j ≠ w at hj
      unfold filteredBid
      split
      · next hj' =>
        have hmax := vickreyWinner_max (filteredBid r t) j
        change filteredBid r t j ≤ filteredBid r t w at hmax
        have h1 : filteredBid r t j = t j := ite_eq_left hj'
        have h2 : filteredBid r t w = t w := ite_eq_left hw
        rw [h1, h2] at hmax
        have : t j = min (t w) (t j) := (min_eq_right hmax).symm
        rw [this]
        exact Finset.single_le_sum (f := fun j => min (t w) (t j))
          (fun k _ => le_min (ht w) (ht k)) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      · linarith [hmin w]
    have hrw : r w ≤ ∑ i, (if r i ≤ t i then r i else 0) := by
      have := Finset.single_le_sum (f := fun i => if r i ≤ t i then r i else 0)
        (fun i _ => hite i) (Finset.mem_univ w)
      exact le_trans (le_of_eq (ite_eq_left hw).symm) this
    have hXle : ∑ j ∈ Finset.univ.erase w, min (t w) (t j) ≤
        ∑ i, ∑ j ∈ Finset.univ.erase i, min (t i) (t j) :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i, min (t i) (t j))
        (fun i _ => hmin i) (Finset.mem_univ w)
    have hr0 : 0 ≤ r w := hr w
    unfold eagerPrice
    rw [← hwdef]
    refine max_le ?_ ?_ <;> linarith [hmin w]
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hite i)
      (Finset.sum_nonneg fun i _ => hmin i)

/-! ### Expected receipts are finite -/

section Finite

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

omit [Nonempty (Fin n)] in
/-- Almost every profile of the product law is nonnegative in every coordinate. -/
private theorem ae_nonneg_pi (h0 : ∀ i, ν i (Iio 0) = 0) :
    ∀ᵐ t ∂(Measure.pi ν), ∀ i, 0 ≤ t i :=
  SingleItemPricing.ae_forall_mem_of_ae ν (s := fun _ => Ici 0)
    fun i => SingleItemPricing.ae_nonneg_of_measure_Iio_zero (h0 i)

omit [Nonempty (Fin n)] in
theorem measure_pi_le_eval (i : Fin n) (s : ℝ) :
    Measure.pi ν {t : Fin n → ℝ | s ≤ t i} = ν i (Ici s) := by
  have hmp := measurePreserving_eval ν i
  exact hmp.measure_preimage measurableSet_Ici.nullMeasurableSet

omit [Nonempty (Fin n)] in
/-- Under the independent product law, for distinct bidders `i` and `j` and real level `s`, the
probability of `s ≤ min (t i) (t j)` is at most `ν i (Ici s) * ν j (Ici s)`. Ties count. -/
theorem measure_pi_le_min_le {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    Measure.pi ν {t : Fin n → ℝ | s ≤ min (t i) (t j)} ≤ ν i (Ici s) * ν j (Ici s) := by
  classical
  set B : Fin n → Set ℝ := fun k => if k = i ∨ k = j then Ici s else univ with hB
  have hsub : {t : Fin n → ℝ | s ≤ min (t i) (t j)} ⊆ univ.pi B := by
    intro t ht k _
    change s ≤ min (t i) (t j) at ht
    simp only [hB]
    split
    · next hk =>
      rcases hk with rfl | rfl
      · exact (le_min_iff.mp ht).1
      · exact (le_min_iff.mp ht).2
    · exact mem_univ _
  refine (measure_mono hsub).trans ?_
  rw [Measure.pi_pi]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ \ {i} := by simp [Ne.symm hij]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hj]
  have hBi : B i = Ici s := by simp [hB]
  have hBj : B j = Ici s := by simp [hB]
  rw [hBi, hBj]
  have hrest : ∏ k ∈ (Finset.univ \ {i}) \ {j}, ν k (B k) ≤ 1 :=
    Finset.prod_le_one fun k _ => prob_le_one
  calc ν i (Ici s) * (ν j (Ici s) * ∏ k ∈ (Finset.univ \ {i}) \ {j}, ν k (B k))
      ≤ ν i (Ici s) * (ν j (Ici s) * 1) := by gcongr
    _ = ν i (Ici s) * ν j (Ici s) := by rw [mul_one]

/-- For a nonnegative, raw-regular probability law `μ` and `s > 0`, the inclusive tail
`μ (Ici s)` is at most `ENNReal.ofReal (2 * revenueCurve μ (1/2) / s)`. -/
theorem measure_Ici_le_of_isRegular {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {s : ℝ} (hs : 0 < s) :
    μ (Ici s) ≤ ENNReal.ofReal (2 * revenueCurve μ (1 / 2) / s) := by
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hs, mul_comm]
  exact mul_acceptProb_le_two_mul_revenueCurve_half h0 hreg s

omit [Nonempty (Fin n)] in
/-- **The smaller of two independent regular values has a finite mean.** For regular laws on
`[0, ∞)` and distinct coordinates `i ≠ j` of the product `Measure.pi ν`,
`∫⁻ min (t i) (t j) < ∞`, whatever the tails of the laws. Both independence and `i ≠ j` matter:
the minimum of a value with itself is that value, whose mean can be infinite (equal-revenue law). -/
theorem lintegral_min_lt_top (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {i j : Fin n} (hij : i ≠ j) :
    ∫⁻ t, ENNReal.ofReal (min (t i) (t j)) ∂(Measure.pi ν) < ⊤ := by
  set Mi := 2 * revenueCurve (ν i) (1 / 2)
  set Mj := 2 * revenueCurve (ν j) (1 / 2)
  have hnn : 0 ≤ᵐ[Measure.pi ν] fun t : Fin n → ℝ => min (t i) (t j) := by
    filter_upwards [ae_nonneg_pi ν h0] with t ht using le_min (ht i) (ht j)
  have hmeas : AEMeasurable (fun t : Fin n → ℝ => min (t i) (t j)) (Measure.pi ν) :=
    ((measurable_pi_apply i).min (measurable_pi_apply j)).aemeasurable
  rw [lintegral_eq_lintegral_meas_le _ hnn hmeas]
  set g : ℝ → ENNReal := fun s =>
    (Ioc (0 : ℝ) 1).indicator 1 s + (Ioi (1 : ℝ)).indicator
      (fun s => ENNReal.ofReal (Mi * Mj * s ^ (-2 : ℝ))) s with hg
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      Measure.pi ν {t : Fin n → ℝ | s ≤ min (t i) (t j)} ≤ g s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    change 0 < s at hs
    rcases le_or_gt s 1 with hs1 | hs1
    · have : g s = 1 := by
        simp [hg, indicator, hs, hs1, not_lt.mpr hs1]
      rw [this]
      exact prob_le_one
    · have : g s = ENNReal.ofReal (Mi * Mj * s ^ (-2 : ℝ)) := by
        simp [hg, indicator, hs1, not_le.mpr hs1]
      rw [this]
      refine (measure_pi_le_min_le ν hij s).trans ?_
      refine (mul_le_mul' (measure_Ici_le_of_isRegular (h0 i) (hreg i) hs)
        (measure_Ici_le_of_isRegular (h0 j) (hreg j) hs)).trans ?_
      have hMi : 0 ≤ Mi := mul_nonneg (by norm_num)
        (revenueCurve_nonneg (h0 i) ⟨by norm_num, by norm_num⟩)
      have hMj : 0 ≤ Mj := mul_nonneg (by norm_num)
        (revenueCurve_nonneg (h0 j) ⟨by norm_num, by norm_num⟩)
      rw [← ENNReal.ofReal_mul (div_nonneg hMi hs.le)]
      apply le_of_eq
      congr 1
      rw [Real.rpow_neg hs.le, Real.rpow_two]
      simp only [Mi, Mj]
      field_simp
  refine (lintegral_mono_ae hle).trans_lt ?_
  refine (setLIntegral_le_lintegral _ g).trans_lt ?_
  have hm1 : Measurable ((Ioc (0 : ℝ) 1).indicator (1 : ℝ → ENNReal)) :=
    measurable_const.indicator measurableSet_Ioc
  rw [hg, lintegral_add_left hm1, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioi]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · simp [Real.volume_Ioc]
  · have hint : IntegrableOn (fun s : ℝ => Mi * Mj * s ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    exact hint.lintegral_lt_top

/-- **The receipt bound.** For a family of measures `ν`, add `ENNReal.ofReal (2 * R_i(1/2))`
for each raw revenue curve `R_i` and the lower integral of `ENNReal.ofReal (min (t i) (t j))`
under `Measure.pi ν` for each ordered pair `i ≠ j`. The sum is in `ℝ≥0∞`. For independent
nonnegative regular probability laws it is finite (`eagerReceiptBound_lt_top`) and bounds the
expected eager receipt at every nonnegative reserve vector (`lintegral_sum_eagerReserve_pay_le`). -/
noncomputable def eagerReceiptBound (ν : Fin n → Measure ℝ) : ENNReal :=
  ∑ i, ENNReal.ofReal (2 * revenueCurve (ν i) (1 / 2)) +
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ t, ENNReal.ofReal (min (t i) (t j)) ∂(Measure.pi ν)

omit [Nonempty (Fin n)] in
/-- For regular laws on `[0, ∞)`, `eagerReceiptBound ν` is finite. -/
theorem eagerReceiptBound_lt_top (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    eagerReceiptBound ν < ⊤ := by
  unfold eagerReceiptBound
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j hj => ?_⟩
  exact lintegral_min_lt_top ν h0 hreg (Ne.symm (Finset.mem_erase.mp hj).1)

/-- For regular laws on `[0, ∞)` and nonnegative reserves `r`, the expected eager receipt (a lower
Lebesgue integral) is at most `eagerReceiptBound ν`. -/
theorem lintegral_sum_eagerReserve_pay_le (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) :
    ∫⁻ t, ENNReal.ofReal (∑ i, (eagerReserve n r).pay t i) ∂(Measure.pi ν) ≤
      eagerReceiptBound ν := by
  have hite_nn : ∀ (t : Fin n → ℝ) i, 0 ≤ (if r i ≤ t i then r i else 0) := fun t i => by
    split
    · exact hr i
    · exact le_rfl
  have hstep : ∀ᵐ t ∂(Measure.pi ν), ENNReal.ofReal (∑ i, (eagerReserve n r).pay t i) ≤
      ∑ i, ENNReal.ofReal (if r i ≤ t i then r i else 0) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (min (t i) (t j)) := by
    filter_upwards [ae_nonneg_pi ν h0] with t ht
    refine (ENNReal.ofReal_le_ofReal (sum_eagerReserve_pay_le_split hr ht)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hite_nn t i)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_min (ht i) (ht j)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hite_nn t i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => le_min (ht i) (ht j))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ENNReal.ofReal_sum_of_nonneg fun j _ => le_min (ht i) (ht j)
  refine (lintegral_mono_ae hstep).trans ?_
  have hm1 : ∀ i, Measurable fun t : Fin n → ℝ =>
      ENNReal.ofReal (if r i ≤ t i then r i else 0) := fun i =>
    (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const).ennreal_ofReal
  have hm2 : ∀ i j, Measurable fun t : Fin n → ℝ => ENNReal.ofReal (min (t i) (t j)) :=
    fun i j => ((measurable_pi_apply i).min (measurable_pi_apply j)).ennreal_ofReal
  rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => hm1 i),
    lintegral_finsetSum _ fun i _ => hm1 i]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hm2 i j]
  simp only [lintegral_finsetSum _ fun j _ => hm2 _ j]
  unfold eagerReceiptBound
  gcongr with i
  -- reserve term
  have hind : (fun t : Fin n → ℝ => ENNReal.ofReal (if r i ≤ t i then r i else 0)) =
      {t : Fin n → ℝ | r i ≤ t i}.indicator (fun _ => ENNReal.ofReal (r i)) := by
    funext t
    by_cases h : r i ≤ t i <;> simp [indicator, h]
  rw [hind, lintegral_indicator_const (measurableSet_le measurable_const (measurable_pi_apply i)),
    measure_pi_le_eval, ← ofReal_measureReal, ← ENNReal.ofReal_mul (hr i)]
  exact ENNReal.ofReal_le_ofReal (mul_acceptProb_le_two_mul_revenueCurve_half (h0 i) (hreg i) _)

/-! ### Integrated revenues are expected revenues -/

/-- For independent nonnegative raw-regular probability laws and a nonnegative reserve vector,
the sum of the bidders' payments in the eager auction is integrable under the product law.
The individual value distributions need not have finite means. -/
theorem integrable_sum_eagerReserve_pay_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) :
    Integrable (fun t => ∑ i, (eagerReserve n r).pay t i) (Measure.pi ν) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (Finset.measurable_sum _ fun i _ => measurable_eagerReserve_pay r i).aestronglyMeasurable
    (ae_of_all _ fun t => revenue_nonneg hr t)).mp ?_
  exact ((lintegral_sum_eagerReserve_pay_le ν h0 hreg hr).trans_lt
    (eagerReceiptBound_lt_top ν h0 hreg)).ne

theorem integrable_eagerReserve_pay_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) (i : Fin n) :
    Integrable (fun t => (eagerReserve n r).pay t i) (Measure.pi ν) := by
  refine Integrable.mono' (integrable_sum_eagerReserve_pay_of_isRegular ν h0 hreg hr)
    (measurable_eagerReserve_pay r i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (eagerReserve_pay_mem hr t i).1]
  exact Finset.single_le_sum (f := fun j => (eagerReserve n r).pay t j)
    (fun j _ => (eagerReserve_pay_mem hr t j).1) (Finset.mem_univ i)

/-- For independent nonnegative raw-regular probability laws and nonnegative reserves, applying
`ENNReal.ofReal` to the real expected eager revenue gives the lower integral of the nonnegative
total payment under the product law. -/
theorem ofReal_eagerReserveRevenue_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (eagerReserveRevenue (Measure.pi ν) r) =
      ∫⁻ t, ENNReal.ofReal (∑ i, (eagerReserve n r).pay t i) ∂Measure.pi ν :=
  ofReal_integral_eq_lintegral_ofReal (integrable_sum_eagerReserve_pay_of_isRegular ν h0 hreg hr)
    (ae_of_all _ fun t => revenue_nonneg hr t)

theorem eagerReserveRevenue_le_toReal_bound (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) :
    eagerReserveRevenue (Measure.pi ν) r ≤ (eagerReceiptBound ν).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (eagerReceiptBound_lt_top ν h0 hreg).ne,
    ofReal_eagerReserveRevenue_of_isRegular ν h0 hreg hr]
  exact lintegral_sum_eagerReserve_pay_le ν h0 hreg hr

/-- **AR is a genuine least upper bound for regular laws**, with no finite-mean hypothesis. The
real benchmark `anonymousReserveBenchmark (Measure.pi ν)` (a real supremum) is the least upper bound
of the expected revenues of the eager auctions with a common reserve `ρ ≥ 0`. -/
theorem isLUB_anonymousReserveBenchmark_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    IsLUB (range fun ρ : {ρ : ℝ // 0 ≤ ρ} =>
        eagerReserveRevenue (Measure.pi ν) (fun _ => (ρ : ℝ)))
      (anonymousReserveBenchmark (Measure.pi ν)) := by
  letI : Nonempty {ρ : ℝ // 0 ≤ ρ} := ⟨⟨0, le_rfl⟩⟩
  exact isLUB_ciSup ⟨(eagerReceiptBound ν).toReal, by
    rintro _ ⟨ρ, rfl⟩
    exact eagerReserveRevenue_le_toReal_bound ν h0 hreg (fun _ => ρ.2)⟩

/-- **The personalized benchmark is a genuine least upper bound for regular laws.** The real
benchmark `personalizedReserveBenchmark (Measure.pi ν)` is the least upper bound of the expected
revenues of the eager auctions with reserves `r ≥ 0`. -/
theorem isLUB_personalizedReserveBenchmark_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    IsLUB (range fun r : {r : Fin n → ℝ // 0 ≤ r} => eagerReserveRevenue (Measure.pi ν) r)
      (personalizedReserveBenchmark (Measure.pi ν)) := by
  letI : Nonempty {r : Fin n → ℝ // 0 ≤ r} := ⟨⟨0, le_rfl⟩⟩
  exact isLUB_ciSup ⟨(eagerReceiptBound ν).toReal, by
    rintro _ ⟨r, rfl⟩
    exact eagerReserveRevenue_le_toReal_bound ν h0 hreg r.2⟩

/-- Under independent nonnegative raw-regular probability laws, the real expected-revenue
supremum over common nonnegative reserves is at most its counterpart over nonnegative reserve
vectors. Values need not have finite means. -/
theorem anonymousReserveBenchmark_le_personalized_of_isRegular (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousReserveBenchmark (Measure.pi ν) ≤ personalizedReserveBenchmark (Measure.pi ν) :=
  (isLUB_anonymousReserveBenchmark_of_isRegular ν h0 hreg).2 (by
    rintro _ ⟨ρ, rfl⟩
    exact (isLUB_personalizedReserveBenchmark_of_isRegular ν h0 hreg).1
      ⟨⟨fun _ => (ρ : ℝ), fun _ => ρ.2⟩, rfl⟩)

/-! ### The extended anonymous-reserve benchmark -/

/-- With a common reserve the extended expected receipt is the extended anonymous-reserve revenue
`SingleItemPricing.anonymousReserveRevenue ν ρ`. -/
theorem lintegral_anonymousReserve_pay_eq (ν : Fin n → Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ t, ENNReal.ofReal (∑ i, (anonymousReserve n ρ).pay t i) ∂Measure.pi ν =
      SingleItemPricing.anonymousReserveRevenue ν ρ := by
  unfold SingleItemPricing.anonymousReserveRevenue
  exact lintegral_congr fun t => by rw [sum_anonymousReserve_pay_eq_reserveReceipt hρ t]

end Finite

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

/-! ### The extended benchmark: finiteness and the factor-four bound -/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve (eagerReceiptBound
  eagerReceiptBound_lt_top lintegral_anonymousReserve_pay_eq lintegral_sum_eagerReserve_pay_le)

variable {n : ℕ} [Nonempty (Fin n)] (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

/-- **The extended anonymous-reserve benchmark of regular laws is finite.** For independent
bidders whose laws are regular probability laws on `[0, ∞)`, the extended benchmark
`SingleItemPricing.anonymousReserveBenchmark ν` (the `ℝ≥0∞` supremum over common reserves `ρ ≥ 0`
of the expected receipt) is less than `⊤`: every such receipt is at most `eagerReceiptBound ν`,
which is finite. No finite mean is assumed. -/
theorem anonymousReserveBenchmark_lt_top_of_isRegular
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    SingleItemPricing.anonymousReserveBenchmark ν < ⊤ :=
  lt_of_le_of_lt (iSup₂_le fun ρ hρ => by
      rw [← lintegral_anonymousReserve_pay_eq ν hρ]
      exact lintegral_sum_eagerReserve_pay_le ν h0 hreg (fun _ => hρ))
    (eagerReceiptBound_lt_top ν h0 hreg)

/-- **OPT ≤ 4 AR for arbitrary regular laws**, against the extended anonymous-reserve
benchmark, from `OPT ≤ 4 AP` and `AP ≤ AR`. The class is that of
`SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular`: the bound is
`ofReal (∫ ∑ x) ≤ 4 · SingleItemPricing.anonymousReserveBenchmark ν` in `ℝ≥0∞`. It holds for each
mechanism of the stated class. It bounds that mechanism’s expected payment, without selecting an
optimal mechanism.

The bidders are independent. Each marginal is a probability law on `[0, ∞)` whose revenue curve
is concave on `(0, 1]`. The class: measurable allocations in `[0, 1]` summing to at most one at each
profile; payments `x` jointly Bochner integrable, of either sign; interim incentive compatibility
for all types and reports in `[0, ∞)`; interim individual rationality at type `0`. The interim
rules are Bochner integrals of report slices, `0` by convention at a report whose payment slice is
not integrable; the `…_of_slices` version assumes every slice at every report `s ≥ 0` integrable.

Source: J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", EC 2009, Theorem
5.1 (§5), for comparison only: the same constant, for independent regular densities (§2) and ex
post truthful, individually rational mechanisms with nonnegative payments; the statement here is a
different, benchmark form. -/
theorem ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ENNReal.ofReal (∫ t, ∑ i, x t i ∂(Measure.pi ν)) ≤
      4 * SingleItemPricing.anonymousReserveBenchmark ν := by
  set AR := SingleItemPricing.anonymousReserveBenchmark ν with hAR
  have hfin : AR ≠ ⊤ := (anonymousReserveBenchmark_lt_top_of_isRegular ν h0 hreg).ne
  have hA : ∀ q, 0 ≤ q → ∫ v, anonymousReceipt q v ∂Measure.pi ν ≤ AR.toReal := fun q hq =>
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      ((SingleItemPricing.ofReal_integral_anonymousReceipt_le_benchmark ν hq).trans
        (SingleItemPricing.anonymousPricingBenchmark_le_anonymousReserveBenchmark ν))
  have h4 := SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular ν
    h0 hreg hpm hp hfeas hx hIC hIR hA
  calc ENNReal.ofReal (∫ t, ∑ i, x t i ∂(Measure.pi ν)) ≤ ENNReal.ofReal (4 * AR.toReal) :=
        ENNReal.ofReal_le_ofReal h4
    _ = 4 * AR := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]
        norm_num

/-- **OPT ≤ 4 AR against the extended benchmark, with integrable report slices.** For the class
of `ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular`, assume each
payment slice is integrable at every report `s ≥ 0`. Then the payments in the incentive constraint
(all types and reports in `[0, ∞)`) and in individual rationality at type `0` are genuine
expectations: `ofReal (∫ ∑ x) ≤ 4 · SingleItemPricing.anonymousReserveBenchmark ν` in `ℝ≥0∞`. -/
theorem ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ENNReal.ofReal (∫ t, ∑ i, x t i ∂(Measure.pi ν)) ≤
      4 * SingleItemPricing.anonymousReserveBenchmark ν :=
  ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular ν h0 hreg hpm hp
    hfeas hx hIC hIR

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing (IsRegular anonymousReceipt
  ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular)

variable {n : ℕ} [Nonempty (Fin n)]

section Finite

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

/-- **The real anonymous-reserve benchmark is the extended one** for regular laws: the real
`anonymousReserveBenchmark (Measure.pi ν)`, mapped to `ℝ≥0∞`, equals the extended
`SingleItemPricing.anonymousReserveBenchmark ν`. This is the bridge
`ofReal_anonymousReserveBenchmark_pi` at a finite extended benchmark
(`SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular`). -/
theorem ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    ENNReal.ofReal (anonymousReserveBenchmark (Measure.pi ν)) =
      SingleItemPricing.anonymousReserveBenchmark ν :=
  ofReal_anonymousReserveBenchmark_pi ν
    (SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular ν h0 hreg).ne

/-- **OPT ≤ 4 AR for arbitrary regular laws**, against the real anonymous-reserve benchmark:
`∫ ∑ x ≤ 4 · anonymousReserveBenchmark (Measure.pi ν)` in `ℝ`. The bound holds for each mechanism
of the stated class. No maximizing mechanism is asserted.

The bidders are independent. Each marginal is a probability law on `[0, ∞)` whose revenue curve
is concave on `(0, 1]`. The class: measurable allocations in `[0, 1]` summing to at most one at each
profile; payments `x` jointly Bochner integrable, of either sign; interim incentive compatibility
for all types and reports in `[0, ∞)`; interim individual rationality at type `0`. The interim
rules are Bochner integrals of report slices, `0` by convention at a report whose payment slice is
not integrable; the `…_of_slices` version assumes every slice at every report `s ≥ 0` integrable.

Source: J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", EC 2009, Theorem
5.1 (§5), for comparison only: the same constant, for independent regular densities (§2) and ex
post truthful, individually rational mechanisms with nonnegative payments; the statement here is a
different, benchmark form. -/
theorem integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * anonymousReserveBenchmark (Measure.pi ν) := by
  have h := ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular ν h0
    hreg hpm hp hfeas hx hIC hIR
  have hAR0 : 0 ≤ anonymousReserveBenchmark (Measure.pi ν) :=
    (eagerReserveRevenue_nonneg (r := fun _ => (0 : ℝ)) (fun _ => le_rfl)).trans
      ((isLUB_anonymousReserveBenchmark_of_isRegular ν h0 hreg).1 ⟨⟨0, le_rfl⟩, rfl⟩)
  rw [← ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular ν h0 hreg,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- **A common reserve within `ε` of the factor-four bound.** Fix a mechanism of the class and
`ε > 0`. Then some reserve `ρ ≥ 0` satisfies
`∫ ∑ x ≤ 4 · eagerReserveRevenue (Measure.pi ν) (fun _ => ρ) + ε`. The reserve may depend on the
mechanism and on `ε`; the statement is one-sided, and no best reserve is claimed to exist (the
supremum over reserves need not be attained, for instance for unbounded regular laws).

The bidders are independent. Each marginal is a probability law on `[0, ∞)` whose revenue curve
is concave on `(0, 1]`. The class: measurable allocations in `[0, 1]` summing to at most one at each
profile; payments `x` jointly Bochner integrable, of either sign; interim incentive compatibility
for all types and reports in `[0, ∞)`; interim individual rationality at type `0`. The interim
rules are Bochner integrals of report slices, `0` by convention at a report whose payment slice is
not integrable; the `…_of_slices` version assumes every slice at every report `s ≥ 0` integrable. -/
theorem exists_anonymousReserve_four_mul_add_of_isRegular
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * eagerReserveRevenue (Measure.pi ν) (fun _ => ρ) + ε := by
  have hOPT := integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular ν h0 hreg
    hpm hp hfeas hx hIC hIR
  have hlub := isLUB_anonymousReserveBenchmark_of_isRegular ν h0 hreg
  obtain ⟨_, ⟨ρ, rfl⟩, hρ⟩ := (lt_isLUB_iff hlub).mp
    (show anonymousReserveBenchmark (Measure.pi ν) - ε / 4 <
      anonymousReserveBenchmark (Measure.pi ν) by linarith)
  exact ⟨ρ, ρ.2, by linarith⟩

/-! ### Genuine report-slice expectations -/

/-- **OPT ≤ 4 AR against the real benchmark, with integrable report slices.** For the class of
`integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular` with, in addition, every
payment slice integrable at every report `s ≥ 0` (genuine interim expectations):
`∫ ∑ x ≤ 4 · anonymousReserveBenchmark (Measure.pi ν)` in `ℝ`. -/
theorem integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * anonymousReserveBenchmark (Measure.pi ν) :=
  integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular ν h0 hreg hpm hp hfeas
    hx hIC hIR

/-- **A common reserve within `ε`, with integrable report slices.** Fix a mechanism of the class
of `exists_anonymousReserve_four_mul_add_of_isRegular` whose payment slices are integrable at every
report `s ≥ 0`, and `ε > 0`. Then some reserve `ρ ≥ 0`, possibly depending on the mechanism and on
`ε`, satisfies `∫ ∑ x ≤ 4 · eagerReserveRevenue (Measure.pi ν) (fun _ => ρ) + ε`. No best reserve
is claimed to exist. -/
theorem exists_anonymousReserve_four_mul_add_of_isRegular_of_slices
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * eagerReserveRevenue (Measure.pi ν) (fun _ => ρ) + ε :=
  exists_anonymousReserve_four_mul_add_of_isRegular ν h0 hreg hpm hp hfeas hx hIC hIR hε

/-! ### The eager auction belongs to the general class -/

/-- **Cross-check.** For regular laws every eager auction with nonnegative reserves satisfies all
hypotheses of the general `OPT ≤ 4 AP` theorem: if `A` bounds the expected receipt of every common
posted price `q ≥ 0`, the eager auction's expected revenue is at most `4 A`. -/
theorem eagerReserveRevenue_le_four_mul_of_anonymous_le (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {r : Fin n → ℝ} (hr : 0 ≤ r) {A : ℝ}
    (hA : ∀ q, 0 ≤ q → ∫ v, anonymousReceipt q v ∂Measure.pi ν ≤ A) :
    eagerReserveRevenue (Measure.pi ν) r ≤ 4 * A :=
  SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular ν h0 hreg
    (measurable_eagerReserve_alloc r) eagerReserve_alloc_mem_Icc sum_eagerReserve_alloc_le_one
    (integrable_eagerReserve_pay_of_isRegular ν h0 hreg hr)
    (fun i b => eagerReserve_isIncentiveCompatibleOn _ hr i 0 b)
    (fun i => eagerReserve_truthfulUtility_nonneg _ hr i 0) hA

end Finite

/-! ### Point masses -/

/-- **Reserves equal to the values extract the highest value.** For values `v ≥ 0`, the eager
auction with reserves `v` collects `v (vickreyWinner v)`, the highest value, at the profile `v`. -/
theorem sum_eagerReserve_pay_self {v : Fin n → ℝ} (hv : 0 ≤ v) :
    ∑ i, (eagerReserve n v).pay v i = v (vickreyWinner v) := by
  have hs : HasSurvivor v v := ⟨Classical.arbitrary _, le_rfl⟩
  have hf : filteredBid v v = v := funext fun j => ite_eq_left le_rfl
  have hw : eagerWinner v v = vickreyWinner v := by rw [eagerWinner, hf]
  have hwin : Wins v v (eagerWinner v v) := ⟨hs, rfl⟩
  rw [revenue_eq, ite_eq_left hs]
  refine le_antisymm ?_ ?_
  · rw [← hw]; exact price_le_bid hv hwin
  · rw [← hw]; exact reserve_le_price hwin

/-- **Point masses: no mechanism beats the monopoly-reserve eager auction.** For point-mass laws
at values `v ≥ 0`, every mechanism with allocations in `[0, 1]` summing to at most `1`, interim
incentive compatibility for all types and reports in `[0, ∞)` and interim individual rationality
at type `0` earns at most the revenue of the eager auction with reserves equal to the values,
which collects the highest value (`sum_eagerReserve_pay_self`). -/
theorem integral_sum_payment_le_eagerReserveRevenue_dirac {v : Fin n → ℝ} (hv : 0 ≤ v)
    {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hIC : ∀ i b, IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi fun j => Measure.dirac (v j)) p i)
      (interimPayment (Measure.pi fun j => Measure.dirac (v j)) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi fun j => Measure.dirac (v j)) p i)
      (interimPayment (Measure.pi fun j => Measure.dirac (v j)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun j => Measure.dirac (v j)) ≤
      eagerReserveRevenue (Measure.pi fun j => Measure.dirac (v j)) v := by
  -- A finite product of point masses is the point mass at the profile (Mathlib).
  have hμ : Measure.pi (fun j => Measure.dirac (v j)) = Measure.dirac v := by
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]
  have hQ : ∀ i s, interimAlloc (Measure.pi fun j => Measure.dirac (v j)) p i s =
      p (Function.update v i s) i := by
    intro i s; rw [interimAlloc, hμ, integral_dirac]
  have hP : ∀ i s, interimPayment (Measure.pi fun j => Measure.dirac (v j)) x i s =
      x (Function.update v i s) i := by
    intro i s; rw [interimPayment, hμ, integral_dirac]
  -- individual rationality at the true value
  have hIRv : ∀ i, x v i ≤ v i * p v i := by
    intro i
    have hvi : (0 : ℝ) ≤ v i := hv i
    have h := (hIC i (v i)).utility_nonneg_of_lowest
      (fun t _ => by rw [hQ]; exact (hp _ i).1) (hIR i) ⟨hvi, le_rfl⟩
    unfold truthfulUtility at h
    rw [hQ, hP, Function.update_eq_self] at h
    linarith
  set M := v (vickreyWinner v) with hM
  have hM0 : 0 ≤ M := hv _
  unfold eagerReserveRevenue
  rw [hμ, integral_dirac, integral_dirac, sum_eagerReserve_pay_self hv]
  calc ∑ i, x v i ≤ ∑ i, v i * p v i := Finset.sum_le_sum fun i _ => hIRv i
    _ ≤ ∑ i, M * p v i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (vickreyWinner_max v i) (hp v i).1
    _ = M * ∑ i, p v i := (Finset.mul_sum _ _ _).symm
    _ ≤ M := mul_le_of_le_one_right hM0 (hfeas v)

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
