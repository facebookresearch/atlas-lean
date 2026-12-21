/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral

@[expose] public section

/-!
# Theorem 1 of Jin, Lu, Tang and Xiao for the library benchmarks

Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019
(pp. 209–228) and *SIAM J. Comput.* 49(5) (2020), pp. 927–958; Theorem 1, the ratio of sequential
posted pricing to anonymous pricing, in the numbering of arXiv:1804.00480v2.

The setting is finitely many independent buyers whose values have probability laws `μ i` on
`[0, ∞)` (`μ i (Iio 0) = 0`) with raw revenue curves concave on `(0, 1]` (`IsRegular`). Prices are
nonnegative, and a buyer whose value equals the price buys: `acceptProb μ p = μ.real [p, ∞)`. The
benchmarks are the library's `ℝ≥0∞`-valued suprema of expected revenues,
`sequentialPostedPriceBenchmark` over orders and nonnegative price vectors and
`anonymousPricingBenchmark` over common prices `p ≥ 0`. A supremum need not be attained by any
price.

* `anonymousPricingBenchmark_lt_top_of_isRegular` and
  `sequentialPostedPriceBenchmark_lt_top_of_isRegular`: in this class both benchmarks are finite,
  even when values are unbounded. The receipts of anonymous prices are bounded above by
  `SingleItemPricing.bddAbove_expectedAnonymousRevenue_of_isRegular`.
* `sequentialPostedPriceBenchmark_le_cStar_mul`: `SPM ≤ cStar · AP`.
* `benchmarks_eq_ofReal_sSup`: both benchmarks are `ENNReal.ofReal` of the real suprema of the
  expected revenues, and `(SPM / AP).toReal` is the quotient of those suprema. For `AP > 0` this
  is the usual ratio; if `AP = 0` then `SPM = 0` and both quotients are `0`.
* `exists_benchmark_family`: for every `ε > 0` a finite regular family has `AP = 1` and
  `SPM ≥ cStar - ε`.
* `isLUB_benchmarkRatios`: over families with `0 < AP` (and `AP < ⊤`, which holds in this class),
  the ratios `SPM / AP` have least upper bound `cStar`. This is a least upper bound; no family is
  claimed to attain it.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

open SingleItemPricing (sequentialPostedPriceRevenue sequentialPostedPriceRevenue_eq
  anonymousPricingBenchmark sequentialPostedPriceBenchmark anonymousReceipt
  expectedAnonymousRevenue_eq ofReal_integral_anonymousReceipt_le_benchmark
  ofReal_sequentialPostedPriceRevenue_le_benchmarkAt sequentialPostedPriceBenchmarkAt_le
  real_Iio_eq_one_sub_acceptProb)

/-! ### Revenue identities -/

/-- For `x s : Fin n → ℝ`, `seqRevenueList` of the list of pairs `(x k, s k)`, `k = 0, …, n − 1`, is
`∑ k, x k * s k * ∏_{m < k} (1 − s m)`. -/
theorem seqRevenueList_ofFn : ∀ {n : ℕ} (x s : Fin n → ℝ),
    seqRevenueList (List.ofFn fun k => (x k, s k)) =
      ∑ k, x k * s k * ∏ m, (if m < k then 1 - s m else 1)
  | 0, _, _ => by simp [seqRevenueList]
  | n + 1, x, s => by
    rw [List.ofFn_succ, seqRevenueList,
      seqRevenueList_ofFn (fun k => x k.succ) (fun k => s k.succ), Fin.sum_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.not_lt_zero, ite_false, Fin.succ_pos, ite_true,
      Fin.succ_lt_succ_iff, Finset.prod_const_one, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **The library sequential revenue is the list formula `seqRevenue`.** At independent probability
laws, the expected revenue of `sequentialPostedPrice σ p` equals `seqRevenue` along the order
`σ 0, σ 1, …`. -/
theorem sequentialPostedPriceRevenue_eq_seqRevenue {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    sequentialPostedPriceRevenue μ σ p = seqRevenue μ ((List.finRange n).map σ) p := by
  rw [sequentialPostedPriceRevenue_eq, seqRevenue, List.map_map, ← List.ofFn_eq_map]
  have h := seqRevenueList_ofFn (fun k => p (σ k)) (fun k => acceptProb (μ (σ k)) (p (σ k)))
  rw [show ((fun i => (p i, acceptProb (μ i) (p i))) ∘ σ) =
      fun k => (p (σ k), acceptProb (μ (σ k)) (p (σ k))) from rfl, h,
    ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_filter, ← Equiv.prod_comp σ]
  simp only [Equiv.symm_apply_apply, real_Iio_eq_one_sub_acceptProb]
  have ha : (μ (σ k)).real (Ici (p (σ k))) = acceptProb (μ (σ k)) (p (σ k)) := rfl
  rw [ha]
  ring

/-- **The library anonymous revenue is the product formula `anonymousRevenue`.** -/
theorem integral_anonymousReceipt_eq {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi μ = anonymousRevenue μ p :=
  expectedAnonymousRevenue_eq μ p

/-- A probability law `μ` with `μ (Iio 0) = 0` and `IsRegular μ` is an `IsRegularLaw`. -/
theorem isRegularLaw_of_isRegular {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (h : IsRegular μ) : IsRegularLaw μ :=
  ⟨⟨inferInstance, h0⟩, h⟩

/-! ### The theorem for the library benchmarks -/

/-- **Theorem 1, upper bound, library benchmarks.** For finitely many independent probability laws
`μ i` on `[0, ∞)` that are regular (`IsRegular`), the sequential posted-price benchmark is at most
`cStar` times the anonymous pricing benchmark. Both benchmarks are finite in this class
(`anonymousPricingBenchmark_lt_top_of_isRegular` and
`sequentialPostedPriceBenchmark_lt_top_of_isRegular`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Theorem 1 (upper bound). -/
theorem sequentialPostedPriceBenchmark_le_cStar_mul {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i)) :
    sequentialPostedPriceBenchmark μ ≤ ENNReal.ofReal cStar * anonymousPricingBenchmark μ := by
  have hC : 0 < cStar := by linarith [AnonymousPricingConstant.two_lt_cStar]
  have hμ : ∀ i, IsRegularLaw (μ i) := fun i => isRegularLaw_of_isRegular (h0 i) (hreg i)
  by_cases hAP : anonymousPricingBenchmark μ = ⊤
  · rw [hAP, ENNReal.mul_top (by simpa using hC)]
    exact le_top
  set A := (anonymousPricingBenchmark μ).toReal with hAdef
  have hAeq : ENNReal.ofReal A = anonymousPricingBenchmark μ := ENNReal.ofReal_toReal hAP
  have hAP' : ∀ x, 0 ≤ x → anonymousRevenue μ x ≤ A := by
    intro x hx
    have h := ofReal_integral_anonymousReceipt_le_benchmark μ hx
    rw [integral_anonymousReceipt_eq] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hAP).1 h
  refine iSup₂_le fun x hx => ?_
  have hp : ∀ i, 0 ≤ x.2 i := hx.2
  have hrev := seqRevenue_le_cStar_mul hμ ((List.nodup_finRange n).map x.1.injective)
    hp hAP'
  rw [← sequentialPostedPriceRevenue_eq_seqRevenue] at hrev
  calc ENNReal.ofReal (sequentialPostedPriceRevenue μ x.1 x.2)
      ≤ ENNReal.ofReal (cStar * A) := ENNReal.ofReal_le_ofReal hrev
    _ = ENNReal.ofReal cStar * anonymousPricingBenchmark μ := by
        rw [ENNReal.ofReal_mul hC.le, hAeq]

/-! ### Both benchmarks are finite for regular laws -/

/-- **The anonymous pricing benchmark is finite for regular laws.** For probability laws `μ i` on
`[0, ∞)` with `IsRegular (μ i)`, `anonymousPricingBenchmark μ < ⊤`: the expected receipts of the
prices `p ≥ 0` are bounded above
(`SingleItemPricing.bddAbove_expectedAnonymousRevenue_of_isRegular`). -/
theorem anonymousPricingBenchmark_lt_top_of_isRegular {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i)) :
    anonymousPricingBenchmark μ < ⊤ :=
  (SingleItemPricing.anonymousPricingBenchmark_lt_top_iff μ).2
    (SingleItemPricing.bddAbove_expectedAnonymousRevenue_of_isRegular μ h0 hreg)

/-- **The sequential posted-price benchmark is finite for regular laws.** For probability laws
`μ i` on `[0, ∞)` with `IsRegular (μ i)`, `sequentialPostedPriceBenchmark μ < ⊤`. -/
theorem sequentialPostedPriceBenchmark_lt_top_of_isRegular {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i)) :
    sequentialPostedPriceBenchmark μ < ⊤ :=
  (sequentialPostedPriceBenchmark_le_cStar_mul μ h0 hreg).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (anonymousPricingBenchmark_lt_top_of_isRegular μ h0 hreg))

/-- **The benchmarks as real suprema, and their ratio.** For probability laws `μ i` on `[0, ∞)`
with `IsRegular (μ i)`, write `A = sSup {anonymousRevenue μ p | p ≥ 0}` and
`S = sSup {sequentialPostedPriceRevenue μ σ p | σ, p ≥ 0}`. Then
`anonymousPricingBenchmark μ = ENNReal.ofReal A`,
`sequentialPostedPriceBenchmark μ = ENNReal.ofReal S` and `(SPM / AP).toReal = S / A`. For `A > 0`
this is the usual ratio. For `A = 0` the extended quotient is `0 / 0 = 0` in `ℝ≥0∞`, and the real
quotient is `S / 0 = 0`. The suprema need not be attained. -/
theorem benchmarks_eq_ofReal_sSup {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i)) :
    anonymousPricingBenchmark μ = ENNReal.ofReal (sSup (anonymousRevenue μ '' Ici 0)) ∧
      sequentialPostedPriceBenchmark μ = ENNReal.ofReal (sSup
        ((fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) => sequentialPostedPriceRevenue μ x.1 x.2) ''
          (univ ×ˢ {p | ∀ i, 0 ≤ p i}))) ∧
      (sequentialPostedPriceBenchmark μ / anonymousPricingBenchmark μ).toReal =
        sSup ((fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
          sequentialPostedPriceRevenue μ x.1 x.2) '' (univ ×ˢ {p | ∀ i, 0 ≤ p i})) /
          sSup (anonymousRevenue μ '' Ici 0) := by
  set SA := anonymousRevenue μ '' Ici 0 with hSA
  set SS := (fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) => sequentialPostedPriceRevenue μ x.1 x.2) ''
    (univ ×ˢ {p | ∀ i, 0 ≤ p i}) with hSS
  have hfun : (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) = anonymousRevenue μ :=
    funext (integral_anonymousReceipt_eq μ)
  have hbddA : BddAbove SA := by
    have h := SingleItemPricing.bddAbove_expectedAnonymousRevenue_of_isRegular μ h0 hreg
    rwa [hfun] at h
  have hzeroA : (0 : ℝ) ∈ SA := ⟨0, le_rfl, by simp [anonymousRevenue]⟩
  have hzeroS : (0 : ℝ) ∈ SS := ⟨(1, fun _ => 0), ⟨mem_univ _, fun _ => le_rfl⟩, by
    simp only
    rw [SingleItemPricing.sequentialPostedPriceRevenue_const, integral_anonymousReceipt_eq]
    simp [anonymousRevenue]⟩
  have hA : anonymousPricingBenchmark μ = ENNReal.ofReal (sSup SA) := by
    rw [SingleItemPricing.anonymousPricingBenchmark_eq, hfun]
    split_ifs with h
    · rfl
    · exact absurd hbddA h
  have hS : sequentialPostedPriceBenchmark μ = ENNReal.ofReal (sSup SS) := by
    have hlt := sequentialPostedPriceBenchmark_lt_top_of_isRegular μ h0 hreg
    rw [SingleItemPricing.sequentialPostedPriceBenchmark_eq] at hlt ⊢
    split_ifs at hlt ⊢ with h
    · rfl
    · exact absurd hlt (lt_irrefl _)
  have hbddS : BddAbove SS := by
    by_contra h
    have hlt := sequentialPostedPriceBenchmark_lt_top_of_isRegular μ h0 hreg
    rw [SingleItemPricing.sequentialPostedPriceBenchmark_eq] at hlt
    split_ifs at hlt with h'
    · exact h h'
    · exact lt_irrefl _ hlt
  refine ⟨hA, hS, ?_⟩
  rw [ENNReal.toReal_div, hA, hS, ENNReal.toReal_ofReal (le_csSup hbddS hzeroS |>.trans' le_rfl),
    ENNReal.toReal_ofReal (le_csSup hbddA hzeroA |>.trans' le_rfl)]

/-- **Theorem 1, lower bound, library benchmarks.** For every `ε > 0` there are finitely many
independent regular value laws whose anonymous pricing benchmark is exactly `1` and whose
sequential posted-price benchmark is at least `cStar - ε`. -/
theorem exists_benchmark_family {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, μ i (Iio 0) = 0) ∧ (∀ i, IsRegular (μ i)) ∧ anonymousPricingBenchmark μ = 1 ∧
      ENNReal.ofReal (cStar - ε) ≤ sequentialPostedPriceBenchmark μ := by
  classical
  obtain ⟨ι, _, μ, order, price, hμ, hnd, hall, hp, hle, h1, hS⟩ := exists_regular_family hε
  set e := hnd.getEquivOfForallMemList order hall
  have he : ∀ k, e k = order.get k := fun _ => rfl
  set μ' : Fin order.length → Measure ℝ := fun k => μ (e k)
  have hprob : ∀ k, IsProbabilityMeasure (μ' k) := fun k => (hμ (e k)).isProb
  have hAPeq : ∀ x, anonymousRevenue μ' x = anonymousRevenue μ x := by
    intro x
    unfold anonymousRevenue
    rw [Equiv.prod_comp e (fun i => refuseProb (μ i) x)]
  refine ⟨order.length, μ', hprob, fun k => (hμ (e k)).nonneg, fun k => (hμ (e k)).concave,
    ?_, ?_⟩
  · apply le_antisymm
    · refine iSup₂_le fun x hx => ?_
      rw [integral_anonymousReceipt_eq, hAPeq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hle x hx)
    · have := ofReal_integral_anonymousReceipt_le_benchmark μ' (p := 1) zero_le_one
      rwa [integral_anonymousReceipt_eq, hAPeq, h1, ENNReal.ofReal_one] at this
  · have hrev : sequentialPostedPriceRevenue μ' 1 (fun k => price (e k)) =
        seqRevenue μ order price := by
      rw [sequentialPostedPriceRevenue_eq_seqRevenue]
      unfold seqRevenue
      congr 1
      have hmap : (List.finRange order.length).map (fun k => e k) = order := by
        simp only [he]
        rw [← List.ofFn_eq_map, List.ofFn_get]
      simp only [Equiv.Perm.coe_one, List.map_id]
      rw [show (fun i => ((fun k => price (e k)) i, acceptProb (μ' i) ((fun k => price (e k)) i)))
          = (fun i => (price i, acceptProb (μ i) (price i))) ∘ (fun k => e k) from rfl,
        ← List.map_map, hmap]
    refine le_trans ?_ ((ofReal_sequentialPostedPriceRevenue_le_benchmarkAt μ' 1
      (p := fun k => price (e k)) fun k => hp (e k)).trans
      (sequentialPostedPriceBenchmarkAt_le μ' 1))
    rw [hrev]
    exact ENNReal.ofReal_le_ofReal hS

/-- Ratios of the sequential posted-price benchmark to a finite, nonzero anonymous pricing
benchmark, over finite families of independent regular value laws. -/
def benchmarkRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i, μ i (Iio 0) = 0) ∧ (∀ i, IsRegular (μ i)) ∧ 0 < anonymousPricingBenchmark μ ∧
    anonymousPricingBenchmark μ < ⊤ ∧
    r = (sequentialPostedPriceBenchmark μ / anonymousPricingBenchmark μ).toReal}

/-- **Theorem 1, library benchmarks.** Over finite families of independent regular probability laws
on `[0, ∞)` with `0 < AP`, the ratios `(SPM / AP).toReal` have least upper bound
`cStar = 2 + ∫₁^∞ (1 - e^{-Q(x)}) dx`. The clause `AP < ⊤` in `benchmarkRatios` holds automatically
(`anonymousPricingBenchmark_lt_top_of_isRegular`). The bound is a supremum: every family has ratio
at most `cStar`, and families come within any `ε > 0` (`exists_benchmark_family`); attainment is
not claimed.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Theorem 1. -/
theorem isLUB_benchmarkRatios : IsLUB benchmarkRatios cStar := by
  have hC : 0 < cStar := by linarith [AnonymousPricingConstant.two_lt_cStar]
  constructor
  · rintro r ⟨n, μ, hprob, h0, hreg, -, -, rfl⟩
    have h := sequentialPostedPriceBenchmark_le_cStar_mul μ h0 hreg
    have hdiv := ENNReal.div_le_of_le_mul h
    calc (sequentialPostedPriceBenchmark μ / anonymousPricingBenchmark μ).toReal
        ≤ (ENNReal.ofReal cStar).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv
      _ = cStar := ENNReal.toReal_ofReal hC.le
  · intro c hc
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, μ, hprob, h0, hreg, hAP, hS⟩ := exists_benchmark_family hε
    have hup := sequentialPostedPriceBenchmark_le_cStar_mul μ h0 hreg
    rw [hAP, mul_one] at hup
    have hfin : sequentialPostedPriceBenchmark μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
    have hmem : (sequentialPostedPriceBenchmark μ / anonymousPricingBenchmark μ).toReal ∈
        benchmarkRatios :=
      ⟨n, μ, hprob, h0, hreg, by rw [hAP]; exact one_pos, by rw [hAP]; exact ENNReal.one_lt_top,
        rfl⟩
    have h1 := hc hmem
    rw [hAP, div_one] at h1
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hS
    linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
