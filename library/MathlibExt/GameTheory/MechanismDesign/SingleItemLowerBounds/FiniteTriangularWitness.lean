/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark
public import MathlibExt.GameTheory.MechanismDesign.FiniteTriangularLaw

/-! # Finite triangular lower-bound witnesses

Two families of independent buyers whose laws are all finite triangular laws
(`IsFiniteTriangularLawWith`: a nondegenerate `triLaw θ` or a point mass).

**Jin et al.'s four buyers with the unbounded buyer clipped at `16`.** For `N > 0`, the law of
`min N V` for `V` distributed as `TRI(∞)` (`triangularInfLaw`) is the triangular law with top
value `N` and scale `1` (`map_min_triangularInfLaw`); its atom at `N` has mass `1 / (N + 1)`.
`jinFourFiniteLaws` replaces the first of Jin et al.'s four buyers (`jinFourLaws`) by this law
with `N = 16` and keeps the other three, including the point mass at `0.7231`.

* Offering `16, v₁, v₂, v₃` in index order earns `16 / 17 · jinFourSPM`
  (`jinFourFinite_offerRevenue`), the same amount as the corresponding offers to the unclipped
  buyers (`jinFour_offerRevenue` at `N = 16`): the first offer `16` is accepted with the same
  probability `1 / 17`.
* Clipping preserves the anonymous reserve benchmark
  (`jinFourFinite_anonymousReserveBenchmark_eq`): for every reserve `0 ≤ r ≤ 16` the sale event
  and the second-highest value keep their laws, because the other three values are almost surely
  at most `v₁ = 1.8512 < 16`, so the revenues agree
(`jinFourFinite_anonymousReserveRevenue_eq`). The four
  tops `16, v₁, v₂, v₃` locate the benchmark (`anonymousReserveBenchmark_eq_iSup_tops`), and the
  reserve `v₃ = 0.7231` still earns it (`jinFourFinite_anonymousReserveBenchmark_eq_v₃`); it lies
  in `(1.0000063, 1.0000064)`. The reserve `16` sells at the tie and earns `16 / 17`; reserves
  above `16` earn `0`; both are strictly below the benchmark
  (`jinFourFinite_anonymousReserveRevenue_lt_of_top_le`). Equality of the benchmarks is not
  uniqueness of the maximizing reserve.
* So `2` times the anonymous reserve benchmark is strictly below the sequential posted-price
  benchmark (`jinFourFinite_benchmark_gap`). With the finite-triangular optimum this gives an
  `OPT / AR` ratio above `2` among finite triangular laws; that step uses the optimum of finite
  triangular laws and is not made here.

The top atom of the clipped law is `1 / (N + 1)`, not the `1 / N` of the lesson's `TRI(N, 1/N)`,
and nothing here concerns the printed decimals for `N = 10⁶` or any limit in `N`. The fourth law is
a point mass, so the four laws are finite triangular laws, not all nondegenerate.

**`TRI(N, 1/N)` with a point mass at `1`.** For `N > 1`, `capTriθ hN` is the triangular law with top
value `N` and scale `N / (N - 1)`, whose top atom has mass `1 / N`. With an independent buyer of
value `1`, the anonymous reserve benchmark is exactly `1` (`capTri_anonymousReserveBenchmark`), and
offering `N` and then `1` earns `2 - 1 / N` (`capTri_offerRevenue`). The capped equal-revenue family
of `CappedEqualRevenue` (`cappedEqualRevenueLaw N`, also with top atom `1 / N` and a buyer of value
`1`) has the same anonymous reserve benchmark `1`, and the same offers earn `2 - 1 / N` there. It is
a different law, supported on `[1, N]` with distribution function `0` below `1`, `1 - 1 / p` for
`1 ≤ p < N` and `1` for `p ≥ N`, and not a finite triangular law; `triLaw (capTriθ hN)` has
distribution function `p / (p + N / (N - 1))` on `[0, N)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Theorem 3 of the author version,
arXiv:1804.00480v2 (2020), for the four buyers; the clipping and the bounds are derived here.
-/

@[expose] public section

open MeasureTheory Set Filter
open MathlibExt.Probability.OrderStatistics
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Clipping `TRI(∞)` -/

/-- **Clipping `TRI(∞)` gives a triangular law.** For `N > 0`, the law of `min N V` for `V`
distributed as `triangularInfLaw` is `triLaw` with top value `N` and scale `1`: distribution
function `t / (t + 1)` on `[0, N)` and an atom of mass `1 / (N + 1)` at `N`. -/
theorem map_min_triangularInfLaw {N : ℝ} (hN : 0 < N) :
    triangularInfLaw.map (min N) = triLaw ⟨N, 1, hN, one_pos⟩ := by
  have hm : Measurable (min N : ℝ → ℝ) := measurable_const.min measurable_id
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, triLaw_Iic]
  by_cases ha : N ≤ a
  · have : (min N) ⁻¹' Iic a = univ := by
      ext v; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_left _ _).trans ha
    rw [this, measure_univ, triCDFFun, ite_eq_left ha, ENNReal.ofReal_one]
  · have : (min N) ⁻¹' Iic a = Iic a := by
      ext v; simp only [mem_preimage, mem_Iic, min_le_iff, ha, false_or]
    rw [this, triCDFFun, ite_eq_right ha, ← ofReal_measureReal (measure_ne_top _ _), triG]
    rcases le_or_gt 0 a with h0 | h0
    · rw [triangularInfLaw_real_Iic h0, max_eq_left h0]
    · rw [triangularInfLaw_real_Iic_of_neg h0, max_eq_right h0.le]; simp

/-! ## The clipped four buyers -/

/-- `TRI(∞)` clipped at `16`: top value `16`, scale `1`, top atom `1 / 17`. -/
noncomputable def jinFourFiniteθ₀ : TriParam := ⟨16, 1, by norm_num, one_pos⟩

/-- The four buyers' laws: `min 16 V` for `V` distributed as `TRI(∞)` (`triLaw jinFourFiniteθ₀`),
`triLaw jinFourθ₁`, `triLaw jinFourθ₂` and the point mass at `0.7231`. -/
noncomputable def jinFourFiniteLaws : Fin 4 → Measure ℝ :=
  ![triLaw jinFourFiniteθ₀, triLaw jinFourθ₁, triLaw jinFourθ₂, Measure.dirac (7231 / 10000)]

instance (i : Fin 4) : IsProbabilityMeasure (jinFourFiniteLaws i) := by
  fin_cases i
  · change IsProbabilityMeasure (triLaw jinFourFiniteθ₀); infer_instance
  · change IsProbabilityMeasure (triLaw jinFourθ₁); infer_instance
  · change IsProbabilityMeasure (triLaw jinFourθ₂); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (7231 / 10000 : ℝ)); infer_instance

/-- The first law is `TRI(∞)` clipped at `16`. -/
theorem jinFourFiniteLaws_zero : jinFourFiniteLaws 0 = triangularInfLaw.map (min 16) :=
  (map_min_triangularInfLaw (by norm_num)).symm

/-- The top atom of the clipped buyer has mass `1 / 17`, the probability that `TRI(∞)` reaches
`16`. -/
theorem jinFourFinite_top_atom :
    acceptProb (triLaw jinFourFiniteθ₀) 16 = 1 / 17 ∧ acceptProb triangularInfLaw 16 = 1 / 17 := by
  constructor
  · rw [acceptProb_triLaw]; norm_num [jinFourFiniteθ₀]
  · rw [acceptProb, triangularInfLaw_real_Ici (by norm_num)]; norm_num

/-- The posted tops `16, v₁, v₂, v₃`, in index order. -/
noncomputable def jinFourFiniteTops : Fin 4 → ℝ := ![16, 1157 / 625, 97 / 100, 7231 / 10000]

/-- The top-atom masses `1 / 17`, `0.2918`, `0.6138`, `1`, in the form of
`IsFiniteTriangularLawWith`. -/
noncomputable def jinFourFiniteTopMass : Fin 4 → ℝ :=
  ![jinFourFiniteθ₀.r / (jinFourFiniteθ₀.v + jinFourFiniteθ₀.r),
    jinFourθ₁.r / (jinFourθ₁.v + jinFourθ₁.r), jinFourθ₂.r / (jinFourθ₂.v + jinFourθ₂.r), 1]

/-- **The four clipped buyers have finite triangular laws.** The laws `jinFourFiniteLaws` (`TRI(∞)`
clipped at `16`, `triLaw jinFourθ₁`, `triLaw jinFourθ₂`, the point mass at `0.7231`) are finite
triangular laws with tops `16`, `1157/625`, `97/100` and `7231/10000` and top-atom masses `1/17`,
`1459/5000`, `3069/5000` and `1` (`jinFourFiniteTops`, `jinFourFiniteTopMass`). -/
theorem isFiniteTriangularLawWith_jinFourFinite (i : Fin 4) :
    IsFiniteTriangularLawWith (jinFourFiniteLaws i) (jinFourFiniteTops i)
      (jinFourFiniteTopMass i) := by
  fin_cases i
  · exact .tri jinFourFiniteθ₀
  · exact .tri jinFourθ₁
  · exact .tri jinFourθ₂
  · exact .dirac (by norm_num)

theorem jinFourFiniteTopMass_eq :
    jinFourFiniteTopMass = ![1 / 17, 1459 / 5000, 3069 / 5000, 1] := by
  ext i; fin_cases i <;> norm_num [jinFourFiniteTopMass, jinFourFiniteθ₀, jinFourθ₁, jinFourθ₂]

/-- The tops are nonincreasing in index order. -/
theorem antitone_jinFourFiniteTops : Antitone jinFourFiniteTops := by
  rw [Fin.antitone_iff_succ_le]
  intro i; fin_cases i <;> norm_num [jinFourFiniteTops]

/-- **Offering the tops in index order earns `16 / 17 · jinFourSPM`.** -/
theorem jinFourFinite_offerRevenue :
    sequentialPostedPriceRevenue jinFourFiniteLaws 1 jinFourFiniteTops = 16 / 17 * jinFourSPM := by
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, jinFourFiniteTops, Fin.isValue,
    Matrix.cons_val, Fin.reduceLT, ite_true, ite_false, mul_one, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]
  change 16 * (1 - (triLaw jinFourFiniteθ₀).real (Iio 16)) +
      1157 / 625 * ((1 - (triLaw jinFourθ₁).real (Iio (1157 / 625))) *
        (triLaw jinFourFiniteθ₀).real (Iio 16)) +
      97 / 100 * ((1 - (triLaw jinFourθ₂).real (Iio (97 / 100))) *
        ((triLaw jinFourFiniteθ₀).real (Iio 16) * (triLaw jinFourθ₁).real (Iio (1157 / 625)))) +
      7231 / 10000 * ((1 - (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (7231 / 10000))) *
        ((triLaw jinFourFiniteθ₀).real (Iio 16) * (triLaw jinFourθ₁).real (Iio (1157 / 625)) *
          (triLaw jinFourθ₂).real (Iio (97 / 100)))) = _
  rw [triLaw_real_Iio_eq _ (by norm_num), triLaw_real_Iio_eq _ (by norm_num),
    triLaw_real_Iio_eq _ (by norm_num)]
  have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio (7231 / 10000)) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  rw [hd]
  simp only [jinFourFiniteθ₀, jinFourθ₁, jinFourθ₂, jinFourSPM, lt_self_iff_false, ite_false]
  norm_num

/-- The same as the unclipped offers with first price `16`. -/
theorem jinFourFinite_offerRevenue_eq_unclipped :
    sequentialPostedPriceRevenue jinFourFiniteLaws 1 jinFourFiniteTops =
      sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 16) := by
  rw [jinFourFinite_offerRevenue, jinFour_offerRevenue (by norm_num)]; norm_num

/-! ## Anonymous reserves -/

/-- The second-highest value of the four clipped buyers is at most `1.8512` almost surely. -/
theorem jinFourFinite_price_le :
    ∀ᵐ b ∂Measure.pi jinFourFiniteLaws, secondHighestBid b ≤ 1157 / 625 := by
  have h := ae_forall_mem_of_ae jinFourFiniteLaws (s := ![univ, Iic (1157 / 625), Iic (97 / 100),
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

/-- Above `445 / 240` (beyond every top but the clipped buyer's) the reserve `r` earns
`r (1 - P(min 16 V < r))`. -/
theorem jinFourFinite_reserveRevenue_high {r : ℝ} (hr : 445 / 240 < r) :
    ∫ b, reserveReceipt r b ∂Measure.pi jinFourFiniteLaws =
      r * (1 - (triLaw jinFourFiniteθ₀).real (Iio r)) := by
  rw [integral_reserveReceipt_of_secondHighestBid_le jinFourFiniteLaws jinFourFinite_price_le
    (by linarith) (by linarith), Fin.prod_univ_four]
  change r * (1 - (triLaw jinFourFiniteθ₀).real (Iio r) * (triLaw jinFourθ₁).real (Iio r) *
    (triLaw jinFourθ₂).real (Iio r) * (Measure.dirac (7231 / 10000 : ℝ)).real (Iio r)) = _
  have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio r) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
      show (7231 / 10000 : ℝ) < r by linarith]
  rw [triLaw_real_Iio_eq jinFourθ₁ (by linarith), triLaw_real_Iio_eq jinFourθ₂ (by linarith),
    ite_eq_left (by simp only [jinFourθ₁]; linarith),
    ite_eq_left (by simp only [jinFourθ₂]; linarith), hd]
  ring

/-- For `445 / 240 < r ≤ 16`, the expected reserve receipt is `r / (r + 1)`, including the top
atom. -/
theorem jinFourFinite_reserveRevenue_of_lt_top {r : ℝ} (hr : 445 / 240 < r) (h16 : r ≤ 16) :
    ∫ b, reserveReceipt r b ∂Measure.pi jinFourFiniteLaws = r / (r + 1) := by
  rw [jinFourFinite_reserveRevenue_high hr, triLaw_real_Iio_eq _ (by linarith),
    ite_eq_right (by simp only [jinFourFiniteθ₀]; linarith)]
  simp only [jinFourFiniteθ₀]
  field_simp
  ring

/-- **The reserve `16` sells at the tie**: the atom of mass `1 / 17` at `16` buys, so the reserve
earns `16 / 17`. -/
theorem jinFourFinite_reserveRevenue_top :
    ∫ b, reserveReceipt 16 b ∂Measure.pi jinFourFiniteLaws = 16 / 17 := by
  rw [jinFourFinite_reserveRevenue_of_lt_top (by norm_num) le_rfl]; norm_num

/-- At any reserve strictly above `16`, the expected reserve receipt of the clipped market is
zero. -/
theorem jinFourFinite_reserveRevenue_of_top_lt {r : ℝ} (hr : 16 < r) :
    ∫ b, reserveReceipt r b ∂Measure.pi jinFourFiniteLaws = 0 := by
  rw [jinFourFinite_reserveRevenue_high (by linarith), triLaw_real_Iio_eq _ (by linarith),
    ite_eq_left (by simp only [jinFourFiniteθ₀]; linarith)]
  ring

/-! ## The exact anonymous reserve benchmark

Clipping the first buyer at `16` changes neither the sale event nor the second-highest value at
any reserve `r ≤ 16`: every other buyer is almost surely at most `v₁ = 1.8512 < 16`. The
location theorem `anonymousReserveBenchmark_eq_iSup_tops` of `AnonymousReserveTops` (four
finite triangular or point-mass buyers, no equal-revenue buyer) reduces the benchmark to the
four tops `16, v₁, v₂, v₃`, and the exact revenues of `JinFourReserveBenchmark` finish it. -/

/-- At or below `16` the clipped laws agree with the unclipped ones on `(-∞, t)`. -/
theorem jinFourFiniteLaws_Iio {t : ℝ} (ht : t ≤ 16) (i : Fin 4) :
    jinFourFiniteLaws i (Iio t) = jinFourLaws i (Iio t) := by
  fin_cases i
  · change jinFourFiniteLaws 0 (Iio t) = triangularInfLaw (Iio t)
    rw [jinFourFiniteLaws_zero, Measure.map_apply
      (show Measurable (min (16 : ℝ)) from measurable_const.min measurable_id) measurableSet_Iio]
    congr 1
    ext v
    simp only [mem_preimage, mem_Iio, min_lt_iff]
    exact ⟨fun h => h.elim (fun h => absurd ht (not_le.2 h)) id, Or.inr⟩
  all_goals rfl

/-- Below `16` the clipped laws agree with the unclipped ones on `(-∞, t]`. -/
theorem jinFourFiniteLaws_Iic {t : ℝ} (ht : t < 16) (i : Fin 4) :
    jinFourFiniteLaws i (Iic t) = jinFourLaws i (Iic t) := by
  fin_cases i
  · change jinFourFiniteLaws 0 (Iic t) = triangularInfLaw (Iic t)
    rw [jinFourFiniteLaws_zero, Measure.map_apply
      (show Measurable (min (16 : ℝ)) from measurable_const.min measurable_id) measurableSet_Iic]
    congr 1
    ext v
    simp only [mem_preimage, mem_Iic, min_le_iff]
    exact ⟨fun h => h.elim (fun h => absurd ht (not_lt.2 h)) id, Or.inr⟩
  all_goals rfl

/-- **Clipping at `16` preserves every reserve revenue up to `16`.** For `0 ≤ r ≤ 16` the
anonymous reserve revenue of the clipped buyers equals that of Jin et al.'s four buyers. -/
theorem jinFourFinite_anonymousReserveRevenue_eq {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 16) :
    anonymousReserveRevenue jinFourFiniteLaws r = anonymousReserveRevenue jinFourLaws r := by
  rw [anonymousReserveRevenue_eq jinFourFiniteLaws hr0, anonymousReserveRevenue_eq jinFourLaws hr0]
  congr 1
  · rcases hr0.eq_or_lt with rfl | hpos
    · simp
    rw [pi_le_highestBid _ hpos, pi_le_highestBid _ hpos]
    simp_rw [jinFourFiniteLaws_Iio hr]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) => ?_
    by_cases h16 : t < 16
    · rw [pi_lt_secondHighestBid_eq _ (hr0.trans ht.le),
        pi_lt_secondHighestBid_eq _ (hr0.trans ht.le)]
      simp_rw [jinFourFiniteLaws_Iic h16]
    · have hv : 1157 / 625 ≤ t := by linarith [not_lt.1 h16]
      rw [jinFour_secondTail_high hv]
      refine measure_mono_null (fun b (hb : t < secondHighestBid b) => ?_)
        (ae_iff.1 jinFourFinite_price_le)
      exact not_le.2 (lt_of_le_of_lt hv hb)

open ReserveBuyer in
/-- The kinds of the clipped buyers: three triangular buyers and a point mass. -/
noncomputable def jinFourFiniteKinds : Fin 4 → ReserveBuyer :=
  ![tri jinFourFiniteθ₀, tri jinFourθ₁, tri jinFourθ₂, point (7231 / 10000)]

theorem jinFourFinite_isLaw : ∀ i, (jinFourFiniteKinds i).IsLaw (jinFourFiniteLaws i) := by
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact ⟨by norm_num, rfl⟩

theorem jinFourFinite_kinds_ne : ∀ i, jinFourFiniteKinds i ≠ ReserveBuyer.equalRevenue := by
  intro i
  fin_cases i <;> simp [jinFourFiniteKinds]

/-- The tops of the clipped buyers are `16`, `v₁`, `v₂` and `v₃`. -/
theorem jinFourFinite_reserveTops :
    reserveTops jinFourFiniteKinds = {16, 1157 / 625, 97 / 100, 7231 / 10000} := by
  ext v
  simp only [reserveTops, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, jinFourFiniteKinds, ReserveBuyer.tops, jinFourFiniteθ₀, jinFourθ₁,
    jinFourθ₂]
  simp

/-- **The anonymous reserve `16` earns `16 / 17` from the clipped buyers.** For the four clipped
buyers `jinFourFiniteLaws`, the anonymous reserve auction with reserve `16` earns `16 / 17`. -/
theorem jinFourFinite_anonymousReserveRevenue_top :
    anonymousReserveRevenue jinFourFiniteLaws 16 = ENNReal.ofReal (16 / 17) := by
  rw [anonymousReserveRevenue_eq_ofReal_integral jinFourFiniteLaws jinFourFinite_price_le
    (by norm_num), jinFourFinite_reserveRevenue_top]

/-- At a reserve strictly above `16`, the clipped market has zero anonymous-reserve revenue. -/
theorem jinFourFinite_anonymousReserveRevenue_of_top_lt {r : ℝ} (hr : 16 < r) :
    anonymousReserveRevenue jinFourFiniteLaws r = 0 := by
  rw [anonymousReserveRevenue_eq_ofReal_integral jinFourFiniteLaws jinFourFinite_price_le
    (by linarith), jinFourFinite_reserveRevenue_of_top_lt hr, ENNReal.ofReal_zero]

/-- **Clipping the first buyer of `jinFourLaws` at `16` preserves the anonymous reserve benchmark:**
`anonymousReserveBenchmark jinFourFiniteLaws = anonymousReserveBenchmark jinFourLaws`. -/
theorem jinFourFinite_anonymousReserveBenchmark_eq :
    anonymousReserveBenchmark jinFourFiniteLaws = anonymousReserveBenchmark jinFourLaws := by
  rw [anonymousReserveBenchmark_eq_iSup_tops jinFourFinite_isLaw jinFourFinite_kinds_ne
    (reserveTops_nonneg jinFourFinite_isLaw), jinFourFinite_reserveTops,
    Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton,
    jinFourFinite_anonymousReserveRevenue_top,
    jinFourFinite_anonymousReserveRevenue_eq (by norm_num) (by norm_num),
    jinFourFinite_anonymousReserveRevenue_eq (by norm_num) (by norm_num),
    jinFourFinite_anonymousReserveRevenue_eq (by norm_num) (by norm_num),
    jinFour_anonymousReserveBenchmark_eq, jinFour_anonymousReserveRevenue_eq (by norm_num),
    jinFour_anonymousReserveRevenue_eq (by norm_num), jinFour_anonymousReserveRevenue_eq
    (by norm_num)]
  have h3 := jinFour_reserveRevenue_v₃_mem
  have hord := jinFour_candidates_order
  refine le_antisymm (sup_le ?_ (sup_le ?_ (sup_le ?_ le_rfl))) (le_sup_of_le_right
    (le_sup_of_le_right le_sup_right))
  · exact ENNReal.ofReal_le_ofReal (by linarith [h3.1])
  · exact ENNReal.ofReal_le_ofReal hord.2.le
  · exact ENNReal.ofReal_le_ofReal (hord.1.trans hord.2).le

/-- **The reserve `v₃ = 0.7231` still earns the benchmark** of the clipped buyers. This
identifies a maximizing reserve; it does not assert uniqueness. -/
theorem jinFourFinite_anonymousReserveBenchmark_eq_v₃ :
    anonymousReserveBenchmark jinFourFiniteLaws =
      anonymousReserveRevenue jinFourFiniteLaws (7231 / 10000) := by
  rw [jinFourFinite_anonymousReserveBenchmark_eq,
    jinFourFinite_anonymousReserveRevenue_eq (by norm_num) (by norm_num),
    jinFour_anonymousReserveBenchmark_eq, jinFour_anonymousReserveRevenue_eq (by norm_num)]

/-- The benchmark of the clipped buyers lies in `(1.0000063, 1.0000064)`. -/
theorem jinFourFinite_anonymousReserveBenchmark_mem :
    ENNReal.ofReal (10000063 / 10000000) < anonymousReserveBenchmark jinFourFiniteLaws ∧
      anonymousReserveBenchmark jinFourFiniteLaws < ENNReal.ofReal (10000064 / 10000000) := by
  rw [jinFourFinite_anonymousReserveBenchmark_eq]
  exact jinFour_anonymousReserveBenchmark_mem

/-- **For the clipped buyers, reserves at or above `16` are not optimal.** For `jinFourFiniteLaws`
and every reserve `r ≥ 16`, the anonymous reserve revenue at `r` is strictly below the anonymous
reserve benchmark. -/
theorem jinFourFinite_anonymousReserveRevenue_lt_of_top_le {r : ℝ} (hr : 16 ≤ r) :
    anonymousReserveRevenue jinFourFiniteLaws r <
      anonymousReserveBenchmark jinFourFiniteLaws := by
  refine lt_of_le_of_lt ?_ jinFourFinite_anonymousReserveBenchmark_mem.1
  rcases hr.eq_or_lt with rfl | hr
  · rw [jinFourFinite_anonymousReserveRevenue_top]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [jinFourFinite_anonymousReserveRevenue_of_top_lt hr]
    exact bot_le

/-- **For the four buyers `jinFourFiniteLaws`, sequential posted prices beat twice the anonymous
reserve:** `2` times their anonymous reserve benchmark is strictly below their sequential
posted-price benchmark. Offering the tops provides the lower bound `16 / 17 · jinFourSPM` for
sequential posted pricing. -/
theorem jinFourFinite_benchmark_gap :
    ENNReal.ofReal (16 / 17 * jinFourSPM) ≤ sequentialPostedPriceBenchmark jinFourFiniteLaws ∧
      2 * anonymousReserveBenchmark jinFourFiniteLaws <
        sequentialPostedPriceBenchmark jinFourFiniteLaws := by
  have hSPM : ENNReal.ofReal (16 / 17 * jinFourSPM) ≤
      sequentialPostedPriceBenchmark jinFourFiniteLaws := by
    have hp : ∀ i, 0 ≤ jinFourFiniteTops i := fun i =>
      (isFiniteTriangularLawWith_jinFourFinite i).v_nonneg
    rw [← jinFourFinite_offerRevenue]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ 1 hp).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1)
  refine ⟨hSPM, lt_of_le_of_lt
    (mul_le_mul' le_rfl jinFourFinite_anonymousReserveBenchmark_mem.2.le) ?_⟩
  refine lt_of_lt_of_le ?_ hSPM
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num [jinFourSPM])]
  norm_num [jinFourSPM]

/-! ## `TRI(N, 1/N)` with a point mass at `1` -/

/-- `TRI(N, 1/N)` for `N > 1`: top value `N`, scale `N / (N - 1)`, top atom `1 / N`. -/
noncomputable def capTriθ {N : ℝ} (hN : 1 < N) : TriParam :=
  ⟨N, N / (N - 1), by linarith, div_pos (by linarith) (by linarith)⟩

/-- `TRI(N, 1/N)` and an independent buyer of value `1`. -/
noncomputable def capTriLaws {N : ℝ} (hN : 1 < N) : Fin 2 → Measure ℝ :=
  ![triLaw (capTriθ hN), Measure.dirac 1]

instance {N : ℝ} (hN : 1 < N) (i : Fin 2) : IsProbabilityMeasure (capTriLaws hN i) := by
  fin_cases i
  · change IsProbabilityMeasure (triLaw (capTriθ hN)); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (1 : ℝ)); infer_instance

/-- The top atom of `TRI(N, 1/N)` has mass `1 / N`. -/
theorem capTri_top_atom {N : ℝ} (hN : 1 < N) : acceptProb (triLaw (capTriθ hN)) N = 1 / N := by
  have hv : (capTriθ hN).v = N := rfl
  have hr : (capTriθ hN).r = N / (N - 1) := rfl
  rw [acceptProb_triLaw, hv, hr, ite_eq_right (lt_irrefl _), max_eq_left (by linarith)]
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N ≠ 0 := by linarith
  field_simp
  ring

/-- **`TRI(N, 1/N)` and the point mass at `1` are finite triangular laws.** For `N > 1`, the two
laws of `capTriLaws hN`, `TRI(N, 1/N)` and the point mass at `1`, are finite triangular laws with
tops `N` and `1` and top-atom masses `1 / N` and `1`. -/
theorem isFiniteTriangularLawWith_capTri {N : ℝ} (hN : 1 < N) (i : Fin 2) :
    IsFiniteTriangularLawWith (capTriLaws hN i) (![N, 1] i)
      (![(capTriθ hN).r / ((capTriθ hN).v + (capTriθ hN).r), 1] i) := by
  fin_cases i
  · exact .tri (capTriθ hN)
  · exact .dirac zero_le_one

/-- **Offering `N` and then `1` earns `2 - 1 / N`.** -/
theorem capTri_offerRevenue {N : ℝ} (hN : 1 < N) :
    sequentialPostedPriceRevenue (capTriLaws hN) 1 ![N, 1] = 2 - 1 / N := by
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceLT, ite_true, ite_false, mul_one,
    ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  change N * (1 - (triLaw (capTriθ hN)).real (Iio N)) +
      1 * ((1 - (Measure.dirac (1 : ℝ)).real (Iio 1)) * (triLaw (capTriθ hN)).real (Iio N)) = _
  have hacc := capTri_top_atom hN
  rw [acceptProb, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio] at hacc
  have hd : (Measure.dirac (1 : ℝ)).real (Iio 1) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  have hF : (triLaw (capTriθ hN)).real (Iio N) = 1 - 1 / N := by linarith
  rw [hd, hF]
  have h2 : N ≠ 0 := by linarith
  field_simp
  ring

/-- The point mass at `1` bounds the second-highest value by `1`. -/
theorem capTri_price_le {N : ℝ} (hN : 1 < N) :
    ∀ᵐ b ∂Measure.pi (capTriLaws hN), secondHighestBid b ≤ 1 := by
  have h := ae_forall_mem_of_ae (capTriLaws hN) (s := ![univ, Iic 1]) (by
      intro i
      fin_cases i
      · exact Eventually.of_forall fun _ => mem_univ _
      · exact (ae_dirac_iff measurableSet_Iic).mpr (le_refl _))
  filter_upwards [h] with b hb
  refine secondHighestBid_le_of_forall_ne zero_le_one 0 fun j hj => ?_
  fin_cases j
  · exact absurd rfl hj
  · exact hb 1

/-- **Every anonymous reserve earns at most `1`.** Up to `1` the price never exceeds `1`; above
`1` only the triangular buyer can buy, and `r · P(V ≥ r) ≤ 1`. -/
theorem capTri_reserveRevenue_le {N : ℝ} (hN : 1 < N) {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi (capTriLaws hN) ≤ 1 := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hI := integrable_reserveReceipt_of_secondHighestBid_le (capTriLaws hN)
      (capTri_price_le hN) hr0
    calc ∫ b, reserveReceipt r b ∂Measure.pi (capTriLaws hN)
        ≤ ∫ _b, (1 : ℝ) ∂Measure.pi (capTriLaws hN) := by
          refine integral_mono_ae hI (integrable_const _) ?_
          filter_upwards [capTri_price_le hN] with b hb
          rw [reserveReceipt_eq_ite hr0]
          split_ifs
          · exact max_le hr1 hb
          · exact zero_le_one
      _ = 1 := by simp
  · rw [integral_reserveReceipt_of_secondHighestBid_le (capTriLaws hN) (capTri_price_le hN)
      (by linarith) hr1.le, Fin.prod_univ_two]
    change r * (1 - (triLaw (capTriθ hN)).real (Iio r) * (Measure.dirac (1 : ℝ)).real (Iio r)) ≤ 1
    have hd : (Measure.dirac (1 : ℝ)).real (Iio r) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, hr1]
    rw [hd, mul_one, triLaw_real_Iio_eq _ hr0]
    split_ifs with h
    · simp
    · simp only [capTriθ] at h ⊢
      push Not at h
      have hN1 : 0 < N - 1 := by linarith
      set R := N / (N - 1) with hRdef
      have hR : 0 < R := div_pos (by linarith) hN1
      have hRN : R * (N - 1) = N := div_mul_cancel₀ _ hN1.ne'
      have key : r * (1 - r / (r + R)) = r * R / (r + R) := by
        field_simp
        ring
      rw [key, div_le_one (by linarith)]
      nlinarith

/-- For `N > 1`, the anonymous-reserve benchmark of `TRI(N, 1/N)` and the point mass at
`1` is `1`. The proof uses reserve `1` for the lower bound. -/
theorem capTri_anonymousReserveBenchmark {N : ℝ} (hN : 1 < N) :
    anonymousReserveBenchmark (capTriLaws hN) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_one]
    exact anonymousReserveBenchmark_le_ofReal (capTriLaws hN) (capTri_price_le hN)
      fun r hr => capTri_reserveRevenue_le hN hr
  · have h := ofReal_integral_reserveReceipt_le_benchmark (capTriLaws hN) zero_le_one
    have h1 : (capTriLaws hN 1).real (Iio 1) = 0 := by
      change (Measure.dirac (1 : ℝ)).real (Iio 1) = 0
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
    rwa [integral_reserveReceipt_of_secondHighestBid_le (capTriLaws hN) (capTri_price_le hN)
      one_pos le_rfl, Fin.prod_univ_two, h1, mul_zero, sub_zero, mul_one,
      ENNReal.ofReal_one] at h

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
