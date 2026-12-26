/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveBenchmark
public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue

/-! # The real and the extended anonymous-reserve benchmarks at a product law

Two anonymous-reserve benchmarks are defined for `n` bidders:

* `PersonalizedReserve.anonymousReserveBenchmark ν`, for a joint law `ν` of the bid profile: the
  real supremum over reserves `ρ ≥ 0` of the Bochner integral of the second-price receipt with
  reserve `ρ`. A nonintegrable receipt contributes `0`, and when the revenues are unbounded above
  they have no real supremum and the real-valued `iSup` returns `0` by convention.
* `SingleItemPricing.anonymousReserveBenchmark μ`, for marginals `μ i` of independent bidders: the
  `ℝ≥0∞` supremum over reserves `r ≥ 0` of the lower integral of the receipt under
  `Measure.pi μ`. An infinite expected receipt or an unbounded family of revenues gives `⊤`.

For `n ≥ 1` bidders and probability marginals, the first at the product law `Measure.pi μ` is the
`toReal` of the second (`PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal`). Both sides
range over the same reserves `ρ ≥ 0`. The equation holds with no integrability hypothesis, and
then both sides can be `0` because of the conventions (`⊤` has `toReal` `0`); a law whose receipts
are genuinely zero also gives `0` on both sides. An informative comparison needs a finite
extended benchmark: then the real benchmark, read in `ℝ≥0∞`, is the extended one
(`PersonalizedReserve.ofReal_anonymousReserveBenchmark_pi`). Separately, when almost every bid is
nonnegative and every bid has a finite mean, the real benchmark is the least upper bound of the
expected revenues (`PersonalizedReserve.isLUB_anonymousReserveBenchmark`).

The equation is about the product law: for a correlated joint law the real benchmark need not
equal the extended benchmark of its marginals.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open SingleItemPricing (reserveReceipt highestBid secondHighestBid secondHighestBid_nonneg
  secondHighestBid_le_highestBid)

variable {n : ℕ} [Nonempty (Fin n)]

/-- Raising a nonnegative reserve from `0` to `r` raises the receipt by at most `r`. -/
private lemma reserveReceipt_le_zero_add {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) :
    reserveReceipt r b ≤ reserveReceipt 0 b + r := by
  rw [SingleItemPricing.reserveReceipt_eq_ite hr, SingleItemPricing.reserveReceipt_eq_ite le_rfl]
  have h0 := secondHighestBid_nonneg b
  split_ifs with h1 h2
  · exact max_le (by linarith [le_max_left (0 : ℝ) (secondHighestBid b)])
      (by linarith [le_max_right (0 : ℝ) (secondHighestBid b)])
  · exact absurd (hr.trans h1) h2
  · linarith [le_max_left (0 : ℝ) (secondHighestBid b)]
  · linarith

/-- Lowering a nonnegative reserve from `r` to `0` raises the receipt by at most `r`. -/
private lemma reserveReceipt_zero_le_add {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) :
    reserveReceipt 0 b ≤ reserveReceipt r b + r := by
  rw [SingleItemPricing.reserveReceipt_eq_ite hr, SingleItemPricing.reserveReceipt_eq_ite le_rfl]
  have h0 := secondHighestBid_nonneg b
  have hsh := secondHighestBid_le_highestBid b
  split_ifs with h1 h2
  · exact (max_le_max hr le_rfl).trans (le_add_of_nonneg_right hr)
  · have h3 := not_le.mp ‹¬ r ≤ highestBid b›
    exact max_le (by linarith) (by linarith)
  · linarith [le_max_left r (secondHighestBid b)]
  · linarith

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- Under probability marginals, the extended revenue at a reserve `r ≥ 0` is finite exactly when
the one at reserve `0` is. -/
private lemma anonymousReserveRevenue_ne_top_iff {r : ℝ} (hr : 0 ≤ r) :
    SingleItemPricing.anonymousReserveRevenue μ r ≠ ⊤ ↔
      SingleItemPricing.anonymousReserveRevenue μ 0 ≠ ⊤ := by
  have key : ∀ {s t c : ℝ}, (∀ b : Fin n → ℝ, reserveReceipt s b ≤ reserveReceipt t b + c) →
      SingleItemPricing.anonymousReserveRevenue μ t ≠ ⊤ →
        SingleItemPricing.anonymousReserveRevenue μ s ≠ ⊤ := by
    intro s t c hle hfin
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top (r := c)⟩) ?_
    unfold SingleItemPricing.anonymousReserveRevenue
    calc ∫⁻ b, ENNReal.ofReal (reserveReceipt s b) ∂Measure.pi μ
        ≤ ∫⁻ b, (ENNReal.ofReal (reserveReceipt t b) + ENNReal.ofReal c) ∂Measure.pi μ :=
          lintegral_mono fun b => (ENNReal.ofReal_le_ofReal (hle b)).trans
            ENNReal.ofReal_add_le
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact ⟨key (reserveReceipt_zero_le_add hr), key (reserveReceipt_le_zero_add hr)⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- At a reserve `r ≥ 0`, the real revenue under the product law is the `toReal` of the extended
revenue. -/
private lemma eagerReserveRevenue_pi_eq_toReal {r : ℝ} (hr : 0 ≤ r) :
    eagerReserveRevenue (Measure.pi μ) (fun _ => r) =
      (SingleItemPricing.anonymousReserveRevenue μ r).toReal := by
  rw [← integral_reserveReceipt_eq hr, SingleItemPricing.anonymousReserveRevenue,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (SingleItemPricing.reserveReceipt_nonneg hr))
      (SingleItemPricing.measurable_reserveReceipt hr).aestronglyMeasurable]

/-- **The real benchmark at a product law is the `toReal` of the extended one.** For `n ≥ 1`
bidders with probability marginals `μ i`, the real anonymous-reserve benchmark at the product law
`Measure.pi μ` equals the `toReal` of the extended anonymous-reserve benchmark of `μ`. No
integrability is assumed; when the extended benchmark is `⊤` both sides are `0`. -/
theorem anonymousReserveBenchmark_pi_eq_toReal :
    anonymousReserveBenchmark (Measure.pi μ) =
      (SingleItemPricing.anonymousReserveBenchmark μ).toReal := by
  unfold anonymousReserveBenchmark SingleItemPricing.anonymousReserveBenchmark
  simp_rw [eagerReserveRevenue_pi_eq_toReal μ (Subtype.prop _)]
  rw [show (⨆ r ∈ Ici (0 : ℝ), SingleItemPricing.anonymousReserveRevenue μ r) =
      ⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, SingleItemPricing.anonymousReserveRevenue μ ρ by
    rw [iSup_subtype']; rfl]
  by_cases h : SingleItemPricing.anonymousReserveRevenue μ 0 = ⊤
  · have hall : ∀ ρ : {ρ : ℝ // 0 ≤ ρ}, SingleItemPricing.anonymousReserveRevenue μ ρ = ⊤ :=
      fun ρ => by
        by_contra hne
        exact ((anonymousReserveRevenue_ne_top_iff μ ρ.2).1 hne) h
    letI : Nonempty {ρ : ℝ // 0 ≤ ρ} := ⟨⟨0, le_rfl⟩⟩
    simp only [hall, ENNReal.toReal_top, iSup_const]
  · rw [ENNReal.toReal_iSup fun ρ => (anonymousReserveRevenue_ne_top_iff μ ρ.2).2 h]

/-- **When the extended benchmark is finite, the two benchmarks agree.** For `n ≥ 1` bidders with
probability marginals `μ i` whose extended anonymous-reserve benchmark is finite, the real
benchmark at the product law, read in `ℝ≥0∞`, is the extended benchmark. -/
theorem ofReal_anonymousReserveBenchmark_pi
    (h : SingleItemPricing.anonymousReserveBenchmark μ ≠ ⊤) :
    ENNReal.ofReal (anonymousReserveBenchmark (Measure.pi μ)) =
      SingleItemPricing.anonymousReserveBenchmark μ := by
  rw [anonymousReserveBenchmark_pi_eq_toReal, ENNReal.ofReal_toReal h]

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
