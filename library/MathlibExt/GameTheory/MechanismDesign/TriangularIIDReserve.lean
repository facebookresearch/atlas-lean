/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BayesianOptimalRevenue
public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveTops
public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone

/-! # Identical finite triangular buyers: the optimum equals the anonymous reserve

Let `n ≥ 1` buyers have independent values with one common finite triangular law `μ`:
* `IsFiniteTriangularLawWith μ v q` holds, meaning either `μ = triLaw θ` with top `v = θ.v > 0`
  and top mass `q ∈ (0, 1)`, or `μ` is the point mass at `v ≥ 0` (top mass `q = 1`).
* `μ` gives probability `q` to the top `v` and none above it.

Write `V = v (1 - (1 - q) ^ n)`. This file proves:

* `anonymousReserveRevenue_iid_top`: the second-price auction with anonymous reserve `v`, where a
  value equal to the reserve sells, has expected revenue exactly `V`. All `n` buyers can sit on
  the top atom at once, and the reserve still sells.
* `anonymousReserveBenchmark_iid`: the anonymous-reserve benchmark, the supremum over all
  reserves `r ≥ 0`, is `V`, attained at the reserve `v`. This is the finite-top location theorem
  `anonymousReserveBenchmark_eq_iSup_tops` with the single top `v`. A reserve above `v` earns `0`.
* `isGreatest_iid_finiteTriangular_optimalRevenue`: over `IsBayesianAdmissible` mechanisms, the
  greatest expected revenue is `V`. This is `isGreatest_finiteTriangular_optimalRevenue` with
  constant tops, and the geometric sum.
* `rawOptimalRevenue_iid_finiteTriangular`: the same value for the raw i.i.d. optimum
  `BulowKlemperer.rawOptimalRevenue μ n`. For identical laws `IsRawAdmissible` and
  `IsBayesianAdmissible` are the same class (`isBayesianAdmissible_const_iff`).
* `rawOptimalRevenue_eq_anonymousReserveBenchmark_iid`: `OPT = AR` in `ℝ≥0∞`. When `0 < v`
  both are positive and finite and their ratio is `1` (`rawOptimalRevenue_div_ar_iid`). For the
  point mass at `0` both are `0`; no ratio is formed.

The two sides are computed separately, each to `V`, so the equality uses neither a general
inequality `AR ≤ OPT` nor an identification of strict-reserve and ties-buy payments. At the top
atom these differ: a reserve equal to the common value `v` sells in `anonymousReserveRevenue`
(`reserveReceipt`), and not in the strict-reserve rule of `SingleItemReserveAuction`.

## Sources

* Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
  *SIAM J. Comput.* 49(5) (2020), 927–958; arXiv:1804.00480v2: Lemma 1 (`OPT = SPM` on finite
  triangular instances, Appendix B) and Lemma 9 (a finite top is a best anonymous reserve,
  Appendix E).
* The i.i.d. specialization and the value `v (1 - (1 - q) ^ n)` are worked in Unit 15
  (Proposition 15.2(b)) of the course *Simple versus optimal mechanisms*; they are not quoted
  from the source.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open ReserveBuyer

variable {n : ℕ} {μ : Measure ℝ} {v q : ℝ}

/-- If `IsFiniteTriangularLawWith μ v q`, there exists a `ReserveBuyer` kind `k` realizing `μ`
with sole top value `v` and `k ≠ equalRevenue`. -/
theorem IsFiniteTriangularLawWith.exists_kind (h : IsFiniteTriangularLawWith μ v q) :
    ∃ k : ReserveBuyer, k.IsLaw μ ∧ k.tops = {v} ∧ k ≠ equalRevenue := by
  cases h with
  | tri θ => exact ⟨ReserveBuyer.tri θ, rfl, rfl, fun h => by cases h⟩
  | dirac hv => exact ⟨ReserveBuyer.point v, ⟨hv, rfl⟩, rfl, fun h => by cases h⟩

private theorem reserveTops_const [Nonempty (Fin n)] {k : ReserveBuyer} (hk : k.tops = {v}) :
    reserveTops (fun _ : Fin n => k) = {v} := by
  ext w
  simp only [reserveTops, Finset.mem_biUnion, Finset.mem_univ, true_and, hk]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Classical.arbitrary _, h⟩⟩

/-- **The geometric sum.** `∑_{k < n} v q (1 - q)^k = v (1 - (1 - q)^n)`, with no division. -/
private theorem sum_geom_top (n : ℕ) (v q : ℝ) :
    ∑ i : Fin n, v * q * (1 - q) ^ (i : ℕ) = v * (1 - (1 - q) ^ n) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => v * q * (1 - q) ^ k) n, ← Finset.mul_sum]
  have hg := geom_sum_mul (1 - q) n
  linear_combination (-v) * hg

/-- **Ties buy at the top.** For `n ≥ 1` buyers with independent values, each with the same law `μ`
satisfying `IsFiniteTriangularLawWith μ v q`, the second-price auction with anonymous reserve `v`
earns `v (1 - (1 - q) ^ n)`: it sells at `v` whenever some value reaches `v`, ties included, and no
value exceeds `v`. -/
theorem anonymousReserveRevenue_iid_top [Nonempty (Fin n)]
    (h : IsFiniteTriangularLawWith μ v q) :
    anonymousReserveRevenue (fun _ : Fin n => μ) v = ENNReal.ofReal (v * (1 - (1 - q) ^ n)) := by
  have := h.isProbabilityMeasure
  obtain ⟨k, hk, htops, hne⟩ := h.exists_kind
  have hv := h.v_nonneg
  have hlaw : ∀ i : Fin n, ((fun _ => k) i).IsLaw ((fun _ => μ) i) := fun _ => hk
  rw [anonymousReserveRevenue_eq _ hv, ofReal_mul_pi_le_highestBid _ hv]
  have htail :
      ∫⁻ t in Ioi v, Measure.pi (fun _ : Fin n => μ) {b | t < secondHighestBid b} = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : v < t) =>
      pi_lt_secondHighestBid_eq_zero_of_lt_tops hlaw (fun i _ hi => absurd hi hne)
        (hv.trans ht.le) fun w hw => ?_).trans (by simp)
    rw [reserveTops_const htops, Finset.mem_singleton] at hw
    exact hw ▸ ht
  rw [htail, add_zero]
  congr 2
  have hI : (μ (Iio v)).toReal = 1 - q := by rw [← measureReal_def, h.real_Iio_top]
  simp only [hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The anonymous-reserve benchmark of identical finite triangular buyers.** For `n ≥ 1` buyers
with independent values, each with the same law `μ` satisfying `IsFiniteTriangularLawWith μ v q`,
the anonymous reserve benchmark is `v (1 - (1 - q) ^ n)`. -/
theorem anonymousReserveBenchmark_iid [Nonempty (Fin n)] (h : IsFiniteTriangularLawWith μ v q) :
    anonymousReserveBenchmark (fun _ : Fin n => μ) = ENNReal.ofReal (v * (1 - (1 - q) ^ n)) := by
  have := h.isProbabilityMeasure
  obtain ⟨k, hk, htops, hne⟩ := h.exists_kind
  have hlaw : ∀ i : Fin n, ((fun _ => k) i).IsLaw ((fun _ => μ) i) := fun _ => hk
  rw [anonymousReserveBenchmark_eq_iSup_tops hlaw (fun _ => hne) (reserveTops_nonneg hlaw),
    reserveTops_const htops, Finset.iSup_singleton, anonymousReserveRevenue_iid_top h]

/-- **The reserve `v` attains the benchmark.** For `n ≥ 1` buyers with independent values, each with
the same law `μ` satisfying `IsFiniteTriangularLawWith μ v q`, the anonymous reserve revenue at the
reserve `v` equals the anonymous reserve benchmark. -/
theorem anonymousReserveRevenue_iid_top_eq_benchmark [Nonempty (Fin n)]
    (h : IsFiniteTriangularLawWith μ v q) :
    anonymousReserveRevenue (fun _ : Fin n => μ) v =
      anonymousReserveBenchmark (fun _ : Fin n => μ) := by
  rw [anonymousReserveRevenue_iid_top h, anonymousReserveBenchmark_iid h]

/-- **A reserve above the top earns nothing.** For `n ≥ 1` buyers with independent values, each with
the same law `μ` satisfying `IsFiniteTriangularLawWith μ v q`, every reserve `r > v` has anonymous
reserve revenue `0`. -/
theorem anonymousReserveRevenue_iid_of_top_lt [Nonempty (Fin n)]
    (h : IsFiniteTriangularLawWith μ v q) {r : ℝ} (hr : v < r) :
    anonymousReserveRevenue (fun _ : Fin n => μ) r = 0 := by
  have := h.isProbabilityMeasure
  obtain ⟨k, hk, htops, hne⟩ := h.exists_kind
  refine anonymousReserveRevenue_eq_zero_of_lt_tops (kind := fun _ => k) (fun _ => hk)
    (fun _ => hne) (h.v_nonneg.trans hr.le) fun w hw => ?_
  rw [reserveTops_const htops, Finset.mem_singleton] at hw
  exact hw ▸ hr

/-- **The Bayesian optimum of identical finite triangular buyers.** For `n` buyers with
independent values, each with the same law `μ` satisfying `IsFiniteTriangularLawWith μ v q`,
`v (1 - (1 - q) ^ n)` is the greatest expected revenue over `IsBayesianAdmissible` mechanisms.
Here `n = 0` is allowed (the value is `0`). -/
theorem isGreatest_iid_finiteTriangular_optimalRevenue (h : IsFiniteTriangularLawWith μ v q) :
    IsGreatest {R | ∃ p x, IsBayesianAdmissible (fun _ : Fin n => μ) p x ∧
        ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin n => μ) = R}
      (v * (1 - (1 - q) ^ n)) := by
  have hG := isGreatest_finiteTriangular_optimalRevenue (fun _ : Fin n => μ) (v := fun _ => v)
    (q := fun _ => q) (fun _ => h) (σ := 1) (fun _ _ _ => le_rfl)
  have hval : sequentialPostedPriceRevenue (fun _ : Fin n => μ) 1 (fun _ => v) =
      v * (1 - (1 - q) ^ n) := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one (fun _ : Fin n => μ) (fun _ => h),
      ← sum_geom_top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_const, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rwa [hval] at hG

/-- **The raw i.i.d. optimum.** For `n` buyers (`n = 0` allowed) with independent values, each
with law `μ` satisfying `IsFiniteTriangularLawWith μ v q`, the raw i.i.d. optimum
`BulowKlemperer.rawOptimalRevenue μ n` is `ENNReal.ofReal (v * (1 - (1 - q) ^ n))`. -/
theorem rawOptimalRevenue_iid_finiteTriangular (h : IsFiniteTriangularLawWith μ v q) :
    BulowKlemperer.rawOptimalRevenue μ n = ENNReal.ofReal (v * (1 - (1 - q) ^ n)) := by
  rw [← bayesianOptimalRevenue_const (n := n) μ]
  exact bayesianOptimalRevenue_eq_of_isLUB
    (isGreatest_iid_finiteTriangular_optimalRevenue (n := n) h).isLUB

/-- **`OPT = AR` for identical finite triangular buyers.** For `n ≥ 1` buyers with independent
values, each with the same law `μ` satisfying `IsFiniteTriangularLawWith μ v q`, the raw i.i.d.
optimum `BulowKlemperer.rawOptimalRevenue μ n` equals the anonymous reserve benchmark.

Source: Unit 15, Proposition 15.2(b) of the course *Simple versus optimal mechanisms*, which
specializes Lemma 1 of Jin, Lu, Tang and Xiao (*SIAM J. Comput.* 49(5) (2020), 927–958;
arXiv:1804.00480v2) to identical buyers; for the anonymous-reserve side, see Lemma 9 of the same
paper. -/
theorem rawOptimalRevenue_eq_anonymousReserveBenchmark_iid [Nonempty (Fin n)]
    (h : IsFiniteTriangularLawWith μ v q) :
    BulowKlemperer.rawOptimalRevenue μ n = anonymousReserveBenchmark (fun _ : Fin n => μ) := by
  rw [rawOptimalRevenue_iid_finiteTriangular h, anonymousReserveBenchmark_iid h]

/-- For `n ≥ 1` buyers with independent values, each with the same law `μ` satisfying
`IsFiniteTriangularLawWith μ v q` and `0 < v`, the anonymous reserve benchmark is positive and
finite, and `OPT / AR = 1`. -/
theorem rawOptimalRevenue_div_ar_iid [Nonempty (Fin n)] (h : IsFiniteTriangularLawWith μ v q)
    (hv : 0 < v) :
    0 < anonymousReserveBenchmark (fun _ : Fin n => μ) ∧
      anonymousReserveBenchmark (fun _ : Fin n => μ) ≠ ⊤ ∧
      BulowKlemperer.rawOptimalRevenue μ n /
        anonymousReserveBenchmark (fun _ : Fin n => μ) = 1 := by
  have hn : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
  have hq0 := h.q_pos
  have hq1 := h.q_le_one
  have hpow : (1 - q) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) hn.ne'
  have hpos : 0 < v * (1 - (1 - q) ^ n) := mul_pos hv (by linarith)
  rw [rawOptimalRevenue_eq_anonymousReserveBenchmark_iid h, anonymousReserveBenchmark_iid h]
  exact ⟨ENNReal.ofReal_pos.2 hpos, ENNReal.ofReal_ne_top,
    ENNReal.div_self (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
