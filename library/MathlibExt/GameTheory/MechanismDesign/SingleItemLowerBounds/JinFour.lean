/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.GridCertificate
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing

@[expose] public section

/-! # Jin et al.'s four buyers: sequential pricing beats 2.15 times anonymous reserves

Jin, Lu, Tang and Xiao (proof of Theorem 3, the four-buyer table) give four independent buyers
`TRI(∞)`, `TRI(1.8512, 0.2918)`, `TRI(0.9700, 0.6138)` and `TRI(0.7231, 1.0000)`, the point mass
at `0.7231`, and report "`AR(vᵢ) ≈ 1.0000` for each `i ∈ {0, 1, 2, 3}`, and thus `AR ≈ 1.0000`"
and "`OPT = 1 + Σ_{i=1}^{3} vᵢ qᵢ ∏_{j=1}^{i-1} (1 - qⱼ) ≈ 2.1596`", by their Lemmas 1 and 9.
Here the printed parameters are read as exact rationals. For `v > 0` and `0 < q < 1`, `TRI(v, q)` is
`triLaw` with top value `v` and scale `r = v q / (1 - q)`, as for the two middle buyers; for
`q = 1` it is the point mass at `v` (`Measure.dirac`), which no finite scale gives, as for the last
buyer. All four laws are regular.

* Offers in index order at the prices `N, v₁, v₂, v₃` with `N ≥ 0` earn exactly
  `N / (N + 1) · jinFourSPM` (`jinFour_offerRevenue`), where `jinFourSPM` is the rational value of
  `1 + Σ_{i=1}^{3} vᵢ qᵢ ∏_{j=1}^{i-1} (1 - qⱼ)` at the printed parameters. Since
  `N / (N + 1) → 1`, these revenues tend to `jinFourSPM` as `N → ∞`; no separate limit theorem
  is stated. No member of this exhibited family earns `jinFourSPM` (`jinFour_offerRevenue_lt`);
  this says nothing about other prices, other orders, the sequential posted-price benchmark or
  any optimum. `jinFourSPM` is a lower bound on the sequential posted-price benchmark
  (`ofReal_jinFourSPM_le_benchmark`). It equals the expression in Jin et al., Lemma 1, but
  optimality of that expression is not proved here. `jinFourSPM_mem` brackets it in
  `(2.15955, 2.15965)`.
* The reserve at the candidate `v₁` earns exactly `5568713891 / 5568750000`, in
  `(0.99995, 1.00005)` (`jinFour_reserveRevenue_v₁`). For these four independent buyers, every
  anonymous reserve `r ≥ 0` earns at most `1.002` (`jinFour_reserveRevenue_le`): on
  `[0, 445 / 240]` by the kernel-checked certificate `gridCheck`, which reads the rational
  distribution functions `jinFourCdfQ` at the nonnegative grid points `m / 240`; above
  `445 / 240`, which exceeds every finite top, the proof computes the whole revenue `r / (r + 1)`,
  earned from the unbounded `TRI(∞)` buyer alone. So the anonymous reserve benchmark lies in
  `[0.99999, 1.002]`. No other finite top reserve (`v₂`, `v₃`) is evaluated individually.
* `jinFour_benchmark_gap`: `2.155` times the anonymous reserve benchmark, and also times the
  anonymous pricing benchmark, is strictly below the sequential posted-price benchmark.

No optimal-auction benchmark is defined or computed here: that the optimum equals `jinFourSPM`
(Jin et al., Lemma 1) and that the best reserve is one of the `vᵢ` (Jin et al., Lemma 9) are not
proved here. The factor `2.155` is the certified bound for the paper's instance, with the
printed parameters read exactly: it exceeds the published strict `2.15` and is distinct from the
paper's rounded `OPT / AR` ratio `2.1596`, which rests on both lemmas.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Theorem 3 of the author version,
arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## The laws -/

/-- `TRI(1.8512, 0.2918)`: top value `v = 1157 / 625` and scale `r = v q / (1 - q)` with
`q = 1459 / 5000` (valid since `v > 0` and `0 < q < 1`). -/
noncomputable def jinFourθ₁ : TriParam := ⟨1157 / 625, 1688063 / 2213125, by norm_num, by norm_num⟩

/-- `TRI(0.9700, 0.6138)`: top value `v = 97 / 100` and scale `r = v q / (1 - q)` with
`q = 3069 / 5000` (valid since `v > 0` and `0 < q < 1`). -/
noncomputable def jinFourθ₂ : TriParam := ⟨97 / 100, 297693 / 193100, by norm_num, by norm_num⟩

/-- The four buyers' value laws, in index order: `TRI(∞)` (`triangularInfLaw`),
`TRI(1.8512, 0.2918)` (`triLaw jinFourθ₁`), `TRI(0.9700, 0.6138)` (`triLaw jinFourθ₂`) and the
point mass at `0.7231`, the source's `TRI(0.7231, 1.0000)`. -/
noncomputable def jinFourLaws : Fin 4 → Measure ℝ :=
  ![triangularInfLaw, triLaw jinFourθ₁, triLaw jinFourθ₂, Measure.dirac (7231 / 10000)]

instance (i : Fin 4) : IsProbabilityMeasure (jinFourLaws i) := by
  fin_cases i
  · change IsProbabilityMeasure triangularInfLaw; infer_instance
  · change IsProbabilityMeasure (triLaw jinFourθ₁); infer_instance
  · change IsProbabilityMeasure (triLaw jinFourθ₂); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (7231 / 10000 : ℝ)); infer_instance

/-- The top atoms carry the published monopoly quantiles `0.2918` and `0.6138`. -/
theorem jinFour_top_atoms :
    acceptProb (triLaw jinFourθ₁) (1157 / 625) = 1459 / 5000 ∧
      acceptProb (triLaw jinFourθ₂) (97 / 100) = 3069 / 5000 := by
  constructor <;> rw [acceptProb_triLaw] <;> norm_num [jinFourθ₁, jinFourθ₂]

theorem isRegular_jinFourLaws (i : Fin 4) : IsRegular (jinFourLaws i) := by
  fin_cases i
  · exact isRegular_triangularInfLaw
  · exact isRegular_triLaw _
  · exact isRegular_triLaw _
  · exact isRegular_dirac _

/-- Buyers `1`, `2`, `3` are almost surely at most `1.8512`, so the second-highest value is. -/
theorem jinFour_price_le : ∀ᵐ b ∂Measure.pi jinFourLaws, secondHighestBid b ≤ 1157 / 625 := by
  have h := ae_forall_mem_of_ae jinFourLaws (s := ![univ, Iic (1157 / 625), Iic (97 / 100),
    Iic (7231 / 10000)]) (by
      intro i
      fin_cases i
      · exact Eventually.of_forall fun _ => mem_univ _
      · exact ae_triLaw_le jinFourθ₁
      · exact ae_triLaw_le jinFourθ₂
      · exact (ae_dirac_iff measurableSet_Iic).mpr (le_refl _))
  filter_upwards [h] with b hb
  refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j hj => ?_
  have := hb j
  fin_cases j
  · exact absurd rfl hj
  · exact this
  · exact le_trans (show _ ≤ (97 / 100 : ℝ) from this) (by norm_num)
  · exact le_trans (show _ ≤ (7231 / 10000 : ℝ) from this) (by norm_num)

/-! ## The reserve certificate -/

/-- Rational formulas for the four buyers' distribution functions, read by the certificate:
`P(Xᵢ ≤ t)` (`strict = false`) or `P(Xᵢ < t)` (`strict = true`). They equal these probabilities
for rational `t ≥ 0` (`jinFour_real_cdf`). For `t < 0` the entries need not agree with them:
buyer `0`'s entry at `t = -1/2` is `-1`, while both probabilities are `0`. -/
def jinFourCdfQ (strict : Bool) (t : ℚ) : Fin 4 → ℚ :=
  ![t / (t + 1),
    if (if strict then 1157 / 625 < t else 1157 / 625 ≤ t) then 1
      else t / (t + 1688063 / 2213125),
    if (if strict then 97 / 100 < t else 97 / 100 ≤ t) then 1 else t / (t + 297693 / 193100),
    if (if strict then 7231 / 10000 < t else 7231 / 10000 ≤ t) then 1 else 0]

theorem jinFour_real_cdf (strict : Bool) {t : ℚ} (ht : 0 ≤ t) (i : Fin 4) :
    (jinFourLaws i).real (if strict then Iio (t : ℝ) else Iic (t : ℝ)) =
      (jinFourCdfQ strict t i : ℝ) := by
  have h3 : (7231 / 10000 : ℝ) = ((7231 / 10000 : ℚ) : ℝ) := by norm_num
  cases strict <;> fin_cases i <;> simp only [jinFourLaws, jinFourCdfQ, Bool.false_eq_true,
    ite_false, ite_true]
  · exact triangularInfLaw_real_Iic_cast ht
  · exact triLaw_real_Iic_cast jinFourθ₁ (by norm_num [jinFourθ₁]) (by norm_num [jinFourθ₁]) ht
  · exact triLaw_real_Iic_cast jinFourθ₂ (by norm_num [jinFourθ₂]) (by norm_num [jinFourθ₂]) ht
  · rw [h3]; exact dirac_real_Iic_cast _ _
  · exact triangularInfLaw_real_Iio_cast ht
  · exact triLaw_real_Iio_cast jinFourθ₁ (by norm_num [jinFourθ₁]) (by norm_num [jinFourθ₁]) ht
  · exact triLaw_real_Iio_cast jinFourθ₂ (by norm_num [jinFourθ₂]) (by norm_num [jinFourθ₂]) ht
  · rw [h3]; exact dirac_real_Iio_cast _ _

/-- **The kernel-checked certificate**: `gridCheck` accepts the bound `1.002` on the grid
`m / 240`, `m < 445`, for the table `jinFourCdfQ` at those nonnegative grid points. -/
theorem jinFour_gridCheck :
    gridCheck 240 445 (501 / 500) (fun m => jinFourCdfQ false ((m : ℚ) / 240))
      (fun m => jinFourCdfQ true ((m : ℚ) / 240)) = true := by
  decide +kernel

/-- **Every anonymous reserve `r ≥ 0` earns at most `1.002`**, for these four independent
buyers. -/
theorem jinFour_reserveRevenue_le {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi jinFourLaws ≤ 501 / 500 := by
  have hcast : ∀ m : ℕ, (m : ℝ) / 240 = (((m : ℚ) / 240 : ℚ) : ℝ) := fun m => by push_cast; rfl
  by_cases hr : r ≤ ((445 : ℕ) : ℝ) / (240 : ℕ)
  · have := reserveRevenue_le_of_gridCheck jinFourLaws (by norm_num) (by norm_num)
      (A := 501 / 500) (g := fun m => jinFourCdfQ false ((m : ℚ) / 240))
      (l := fun m => jinFourCdfQ true ((m : ℚ) / 240))
      (fun m _ i => by
        push_cast
        rw [hcast]; exact jinFour_real_cdf false (by positivity) i)
      (fun k _ i => by
        push_cast
        rw [hcast]; exact jinFour_real_cdf true (by positivity) i)
      (jinFour_price_le.mono fun b hb => hb.trans (by norm_num)) jinFour_gridCheck hr0 hr
    rwa [show ((501 / 500 : ℚ) : ℝ) = 501 / 500 by norm_num] at this
  · push_cast at hr
    rw [not_le] at hr
    rw [integral_reserveReceipt_of_secondHighestBid_le jinFourLaws jinFour_price_le
      (by linarith) (by linarith), Fin.prod_univ_four]
    change r * (1 - triangularInfLaw.real (Iio r) * (triLaw jinFourθ₁).real (Iio r) *
      (triLaw jinFourθ₂).real (Iio r) * (Measure.dirac (7231 / 10000 : ℝ)).real (Iio r)) ≤ _
    rw [triangularInfLaw_real_Iio hr0, triLaw_real_Iio_eq _ hr0, triLaw_real_Iio_eq _ hr0,
      ite_eq_left (by simp only [jinFourθ₁]; linarith),
      ite_eq_left (by simp only [jinFourθ₂]; linarith)]
    have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio r) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
        show (7231 / 10000 : ℝ) < r by linarith]
    rw [hd]
    have h1 : r * (1 - r / (r + 1) * 1 * 1 * 1) = r / (r + 1) := by field_simp; ring
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith

/-- **The candidate reserve `v₁ = 1.8512` earns exactly** `v₁ (1 - v₁ / (v₁ + 1) · (1 - q₁))`.
This is the revenue at one reserve, not the best reserve. -/
theorem jinFour_reserveRevenue_v₁ :
    ∫ b, reserveReceipt (1157 / 625) b ∂Measure.pi jinFourLaws = 5568713891 / 5568750000 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le jinFourLaws jinFour_price_le
    (by norm_num) le_rfl, Fin.prod_univ_four]
  change (1157 / 625 : ℝ) * (1 - triangularInfLaw.real (Iio (1157 / 625)) *
    (triLaw jinFourθ₁).real (Iio (1157 / 625)) * (triLaw jinFourθ₂).real (Iio (1157 / 625)) *
    (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (1157 / 625))) = _
  rw [triangularInfLaw_real_Iio (by norm_num), triLaw_real_Iio_eq _ (by norm_num),
    triLaw_real_Iio_eq _ (by norm_num)]
  have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (1157 / 625)) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]; norm_num
  rw [hd]
  norm_num [jinFourθ₁, jinFourθ₂]

theorem jinFour_reserveRevenue_v₁_mem :
    (5568713891 / 5568750000 : ℝ) ∈ Ioo (99995 / 100000) (100005 / 100000) := by
  constructor <;> norm_num

/-! ## The limit of the fixed-order offers -/

/-- The rational number `539901330301 / 250000000000`: the value at the printed parameters of
the expression `1 + Σ_{i=1}^{3} vᵢ qᵢ ∏_{j=1}^{i-1} (1 - qⱼ)` of Jin et al., Lemma 1. Optimality of
that expression is not proved here. -/
noncomputable def jinFourSPM : ℝ := 539901330301 / 250000000000

theorem jinFourSPM_mem : jinFourSPM ∈ Ioo (215955 / 100000) (215965 / 100000) := by
  constructor <;> norm_num [jinFourSPM]

/-- The prices `N, v₁, v₂, v₃`, offered in index order. The vector is defined for every real `N`;
only `N ≥ 0` gives nonnegative prices, as in the paper's model, and the theorems about it take
`N ≥ 0`. -/
noncomputable def jinFourOffers (N : ℝ) : Fin 4 → ℝ := ![N, 1157 / 625, 97 / 100, 7231 / 10000]

/-- **Expected revenue of the offer vector** `(N, v₁, v₂, v₃)` in index order: for every first
price `N ≥ 0` the whole sequence, not its first offer alone, earns exactly
`N / (N + 1) · jinFourSPM`. -/
theorem jinFour_offerRevenue {N : ℝ} (hN : 0 ≤ N) :
    sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers N) = N / (N + 1) * jinFourSPM := by
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, jinFourOffers, Fin.isValue, Matrix.cons_val,
    Fin.reduceLT, ite_true, ite_false, mul_one, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]
  change N * (1 - triangularInfLaw.real (Iio N)) +
      1157 / 625 * ((1 - (triLaw jinFourθ₁).real (Iio (1157 / 625))) *
        triangularInfLaw.real (Iio N)) +
      97 / 100 * ((1 - (triLaw jinFourθ₂).real (Iio (97 / 100))) *
        (triangularInfLaw.real (Iio N) * (triLaw jinFourθ₁).real (Iio (1157 / 625)))) +
      7231 / 10000 * ((1 - (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (7231 / 10000))) *
        (triangularInfLaw.real (Iio N) * (triLaw jinFourθ₁).real (Iio (1157 / 625)) *
          (triLaw jinFourθ₂).real (Iio (97 / 100)))) = _
  rw [triangularInfLaw_real_Iio hN, triLaw_real_Iio_eq _ (by norm_num),
    triLaw_real_Iio_eq _ (by norm_num)]
  have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (7231 / 10000)) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  rw [hd]
  simp only [jinFourθ₁, jinFourθ₂, jinFourSPM, lt_self_iff_false, ite_false]
  field_simp
  ring

/-- **No member of the exhibited family attains `jinFourSPM`**: the offer vector
`(N, v₁, v₂, v₃)` in index order earns `N / (N + 1) · jinFourSPM < jinFourSPM` for every `N ≥ 0`.
This concerns this family only, not other prices, other orders, the sequential posted-price
benchmark or any optimum. -/
theorem jinFour_offerRevenue_lt {N : ℝ} (hN : 0 ≤ N) :
    sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers N) < jinFourSPM := by
  rw [jinFour_offerRevenue hN]
  have hS : 0 < jinFourSPM := by norm_num [jinFourSPM]
  have : N / (N + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- **The sequential posted-price benchmark is at least `jinFourSPM`.** Whether the benchmark
exceeds `jinFourSPM` or is attained is not addressed; no offer vector `(N, v₁, v₂, v₃)` with
`N ≥ 0` reaches `jinFourSPM` (`jinFour_offerRevenue_lt`). -/
theorem ofReal_jinFourSPM_le_benchmark :
    ENNReal.ofReal jinFourSPM ≤ sequentialPostedPriceBenchmark jinFourLaws := by
  have hle : ∀ N : ℝ, 0 ≤ N →
      ENNReal.ofReal (N / (N + 1) * jinFourSPM) ≤ sequentialPostedPriceBenchmark jinFourLaws := by
    intro N hN
    have hp : ∀ i, 0 ≤ jinFourOffers N i := by
      intro i; fin_cases i <;> simp [jinFourOffers, hN] <;> norm_num
    rw [← jinFour_offerRevenue hN]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ 1 hp).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1)
  have hlim : Tendsto (fun N : ℝ => ENNReal.ofReal (N / (N + 1) * jinFourSPM)) atTop
      (𝓝 (ENNReal.ofReal (1 * jinFourSPM))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
    have : Tendsto (fun N : ℝ => 1 - 1 / (N + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_id))
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with N hN
    field_simp
    ring
  rw [one_mul] at hlim
  exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono hle)

/-! ## The proved bound: sequential posted prices versus anonymous reserves -/

/-- The anonymous reserve benchmark lies between the revenue `5568713891 / 5568750000` of the
candidate reserve `v₁` and `1.002`. -/
theorem jinFour_reserveBenchmark_mem :
    ENNReal.ofReal (5568713891 / 5568750000) ≤ anonymousReserveBenchmark jinFourLaws ∧
      anonymousReserveBenchmark jinFourLaws ≤ ENNReal.ofReal (501 / 500) := by
  constructor
  · rw [← jinFour_reserveRevenue_v₁]
    exact ofReal_integral_reserveReceipt_le_benchmark jinFourLaws (by norm_num)
  · exact anonymousReserveBenchmark_le_ofReal jinFourLaws jinFour_price_le
      fun r hr => jinFour_reserveRevenue_le hr

/-- **Jin et al., Theorem 3, four buyers, as a benchmark gap.** The buyers' laws are regular,
and `2.155` times the anonymous reserve benchmark, and also times the anonymous pricing
benchmark, is strictly below the sequential posted-price benchmark. `2.155` is the certified
bound for the paper's instance; it exceeds the published strict `2.15` and is not the paper's
rounded `OPT / AR` ratio `2.1596`. -/
theorem jinFour_benchmark_gap :
    (∀ i, IsRegular (jinFourLaws i)) ∧
    ENNReal.ofReal (431 / 200) * anonymousReserveBenchmark jinFourLaws <
      sequentialPostedPriceBenchmark jinFourLaws ∧
    ENNReal.ofReal (431 / 200) * anonymousPricingBenchmark jinFourLaws <
      sequentialPostedPriceBenchmark jinFourLaws := by
  have hAR : ENNReal.ofReal (431 / 200) * anonymousReserveBenchmark jinFourLaws <
      sequentialPostedPriceBenchmark jinFourLaws := by
    refine lt_of_le_of_lt (mul_le_mul' le_rfl jinFour_reserveBenchmark_mem.2) ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine lt_of_lt_of_le ?_ ofReal_jinFourSPM_le_benchmark
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num [jinFourSPM])]
    norm_num [jinFourSPM]
  exact ⟨isRegular_jinFourLaws, hAR, lt_of_le_of_lt (mul_le_mul' le_rfl
    (anonymousPricingBenchmark_le_anonymousReserveBenchmark jinFourLaws)) hAR⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
