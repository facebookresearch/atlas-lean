/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # The capped equal-revenue family: offers in a fixed order approach twice anonymous pricing

Two independent bidders. Bidder `0` has the *capped equal-revenue* value
`min H (1 / (1 - U))` with `U` uniform on `[0, 1)`: for a cap `H ≥ 1` it accepts any price
`p ∈ [1, H]` with probability exactly `1 / p`, and its law has an atom of mass `1 / H` at `H`;
for `H < 1` its law is the point mass at `H`. Bidder `1` has the deterministic value `1`. For
`H ≥ 1` both laws are regular. The results assume a cap `H ≥ 1` unless stated otherwise: the
bound on anonymous prices holds for every real `H` and every real price `p`, and
`cappedEqualRevenue_ratio_lt_two` is a numerical inequality for every `H > 0`.

Jin et al. define anonymous pricing and anonymous reserves at prices `p ≥ 0` (§1, §2.2). Here
the anonymous-price statements range over every real `p`; for `p < 0` the receipt is `p`, since
bidder `1` always accepts. The reserve statements keep `r ≥ 0`.

* Offering `H` to bidder `0` and then `1` to bidder `1` is a DSIC, individually rational,
  deterministic mechanism with expected revenue `2 - 1 / H`
  (`cappedEqualRevenue_offerRevenue`).
* Every anonymous price `p`, of either sign, earns at most `1`, and the price `1` earns exactly `1`
  (`cappedEqualRevenue_anonymousRevenue_le`, `cappedEqualRevenue_anonymousRevenue_one`), so the
  best price earns `1`; this is a bound at every price, not the value at every price.
* Every anonymous reserve `r ≥ 0` earns at most `1` under the actual laws, and the reserve `1`
  earns exactly `1` (`cappedEqualRevenue_reserveRevenue_le`,
  `cappedEqualRevenue_reserveRevenue_one`), so the best reserve earns `1`; again a bound at every
  reserve, not the value at every reserve.
* In the extended benchmarks: anonymous pricing and anonymous reserve benchmarks are exactly `1`,
  the sequential posted-price benchmark is at least `2 - 1 / H`
  (`cappedEqualRevenue_exact_benchmarks`).

So for `H ≥ 1` the sequential posted-price benchmark is at least `(2 - 1 / H)` times the best
anonymous price or anonymous reserve revenue; no optimal-auction benchmark is defined or computed
here. For caps `H ≥ 1` the exhibited offers' ratio to the best anonymous price or reserve is
`2 - 1 / H`; it tends to `2` as `H → ∞` (`cappedEqualRevenue_ratio_tendsto`,
`exists_cappedEqualRevenue_gt`) and is below `2`. This is a statement about the exhibited family,
not an upper bound on what other mechanisms can earn in a finite market. The numerical inequality
`2 - 1 / H < 2` (`cappedEqualRevenue_ratio_lt_two`) holds for every `H > 0`, but for `0 < H < 1`
the expression is not the offers' ratio: at `H = 1 / 2` the offers earn `1 / 2`, the price `1`
earns `1`, and the ratio is `1 / 2`, not `2 - 1 / (1 / 2) = 0`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; author version arXiv:1804.00480v2 (2020).
Their Example 4 (§5) has the uncapped equal-revenue buyer `F(p) = 1 - 1 / p` and a buyer of
value `1`, with `AR = AP = 1` and `OPT = SPM = 2`, the latter by the limiting convention of posting
the price `∞` to the first buyer and then `1` to the second; it does not exhibit finite offers
earning `2`. Their §1.1 credits this two-buyer factor-`2` lower bound to J. Hartline and
T. Roughgarden, "Simple versus optimal mechanisms", EC 2009. Here the cap `H` replaces the tail
above `H` by an atom and the first offer is the finite price `H`, so every revenue is an exact
finite expectation.
-/

open Set MeasureTheory Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The capped equal-revenue value `min H (1 / (1 - u))`. For a draw `u` uniform on `[0, 1)`,
`1 / (1 - u)` has the uncapped equal-revenue law `F(p) = 1 - 1 / p` on `[1, ∞)` of Jin et al.,
Example 4, and the value caps it at `H`: for `H ≥ 1` it lies in `[1, H]`, and for `H < 1` it equals
`H` at every sampled `u`. At the unsampled endpoint `u = 1`, the value is `min H 0`. -/
noncomputable def cappedEqualRevenueValue (H u : ℝ) : ℝ := min H (1 / (1 - u))

theorem measurable_cappedEqualRevenueValue (H : ℝ) :
    Measurable (cappedEqualRevenueValue H) :=
  measurable_const.min (by fun_prop)

/-- The capped equal-revenue law with cap `H`: the law of `cappedEqualRevenueValue H u` for `u`
uniform on `[0, 1)`. For `H ≥ 1` it accepts every price `p ∈ [1, H]` with probability `1 / p` and
has an atom of mass `1 / H` at `H`; for `H < 1` it is the point mass at `H`. Jin et al., Example 4,
use the uncapped law `F(p) = 1 - 1 / p` on `[1, ∞)`; the cap replaces its tail above `H` by the
atom at `H`. -/
noncomputable def cappedEqualRevenueLaw (H : ℝ) : Measure ℝ :=
  unitUniform.map (cappedEqualRevenueValue H)

instance (H : ℝ) : IsProbabilityMeasure (cappedEqualRevenueLaw H) :=
  isProbabilityMeasure_map_unitUniform (measurable_cappedEqualRevenueValue H)

section Law

variable {H : ℝ}

theorem one_le_cappedEqualRevenueValue (hH : 1 ≤ H) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    1 ≤ cappedEqualRevenueValue H u := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have : 1 ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1]; linarith [hu.1]
  exact le_min hH this

theorem cappedEqualRevenueLaw_real_Iio_of_le_one (hH : 1 ≤ H) {p : ℝ} (hp : p ≤ 1) :
    (cappedEqualRevenueLaw H).real (Iio p) = 0 := by
  rw [cappedEqualRevenueLaw, map_unitUniform_real (measurable_cappedEqualRevenueValue H)
    measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_empty ?_
    (measurable_cappedEqualRevenueValue H measurableSet_Iio)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
  intro hu hu'
  linarith [one_le_cappedEqualRevenueValue hH hu']

theorem cappedEqualRevenueLaw_real_Iio_of_mem {p : ℝ} (hp1 : 1 ≤ p)
    (hpH : p ≤ H) : (cappedEqualRevenueLaw H).real (Iio p) = 1 - 1 / p := by
  have hp0 : 0 < p := by linarith
  rw [cappedEqualRevenueLaw, map_unitUniform_real (measurable_cappedEqualRevenueValue H)
    measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_Ico (by
      rw [sub_nonneg, div_le_one hp0]; exact hp1) ?_
    (measurable_cappedEqualRevenueValue H measurableSet_Iio)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ico, cappedEqualRevenueValue]
  constructor
  · rintro ⟨h, hu0, hu1⟩
    have h1 : 0 < 1 - u := by linarith
    refine ⟨hu0, ?_⟩
    rcases min_lt_iff.mp h with h | h
    · linarith
    · rw [div_lt_iff₀ h1] at h
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hp0]
      linarith
  · rintro ⟨hu0, hu⟩
    have hu1 : u < 1 := by
      have : 0 < 1 / p := by positivity
      linarith
    have h1 : 0 < 1 - u := by linarith
    refine ⟨min_lt_iff.mpr (Or.inr ?_), hu0, hu1⟩
    rw [div_lt_iff₀ h1]
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hp0] at hu
    linarith

theorem cappedEqualRevenueLaw_real_Iio_of_lt {p : ℝ} (hp : H < p) :
    (cappedEqualRevenueLaw H).real (Iio p) = 1 := by
  rw [cappedEqualRevenueLaw, map_unitUniform_real (measurable_cappedEqualRevenueValue H)
    measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_self (fun u _ => ?_)
    (measurable_cappedEqualRevenueValue H measurableSet_Iio)
  exact lt_of_le_of_lt (min_le_left _ _) hp

/-- Acceptance probability at a price in `[1, H]` is exactly `1 / p`. -/
theorem cappedEqualRevenueLaw_real_Ici {p : ℝ} (hp1 : 1 ≤ p) (hpH : p ≤ H) :
    (cappedEqualRevenueLaw H).real (Ici p) = 1 / p := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    cappedEqualRevenueLaw_real_Iio_of_mem hp1 hpH]
  ring

/-- For a cap `H ≥ 1`, the top atom: the value equals the cap with probability `1 / H`. -/
theorem cappedEqualRevenueLaw_real_singleton (hH : 1 ≤ H) :
    (cappedEqualRevenueLaw H).real {H} = 1 / H := by
  have hIoi : (cappedEqualRevenueLaw H).real (Ioi H) = 0 := by
    rw [cappedEqualRevenueLaw, map_unitUniform_real (measurable_cappedEqualRevenueValue H)
      measurableSet_Ioi]
    refine unitUniform_real_of_inter_eq_empty ?_
      (measurable_cappedEqualRevenueValue H measurableSet_Ioi)
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h
    exact absurd (min_le_left H (1 / (1 - u))) (not_le.mpr h)
  have hsplit : Ici H = {H} ∪ Ioi H := by
    ext x; simp [le_iff_eq_or_lt]
  have h := cappedEqualRevenueLaw_real_Ici hH le_rfl
  rw [hsplit, measureReal_union (by simp) measurableSet_Ioi, hIoi, add_zero] at h
  exact h

theorem ae_cappedEqualRevenueLaw_mem (hH : 1 ≤ H) :
    ∀ᵐ x ∂cappedEqualRevenueLaw H, x ∈ Icc 1 H := by
  rw [cappedEqualRevenueLaw]
  refine (ae_map_iff (measurable_cappedEqualRevenueValue H).aemeasurable
    measurableSet_Icc).mpr ?_
  rw [unitUniform, ae_restrict_iff' measurableSet_Ico]
  exact Eventually.of_forall fun u hu =>
    ⟨one_le_cappedEqualRevenueValue hH hu, min_le_left _ _⟩

/-- For a cap `H ≥ 1`, the revenue curve of the capped equal-revenue law is concave on `[0, 1]`.
-/
theorem concaveOn_revenueCurve_cappedEqualRevenueLaw (hH : 1 ≤ H) :
    ConcaveOn ℝ (Icc 0 1) (revenueCurve (cappedEqualRevenueLaw H)) := by
  have hH0 : 0 < H := by linarith
  have hsurv : ∀ p, (cappedEqualRevenueLaw H).real (Ici p) =
      if p ≤ 1 then 1 else if p ≤ H then 1 / p else 0 := by
    intro p
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
    split_ifs with h1 h2
    · rw [cappedEqualRevenueLaw_real_Iio_of_le_one hH h1]; ring
    · rw [cappedEqualRevenueLaw_real_Iio_of_mem (le_of_lt (not_le.mp h1)) h2]; ring
    · rw [cappedEqualRevenueLaw_real_Iio_of_lt (not_le.mp h2)]; ring
  have hcurve : Set.EqOn ((fun q : ℝ => H * q + 0) ⊓ (fun q : ℝ => 0 * q + 1))
      (revenueCurve (cappedEqualRevenueLaw H)) (Icc 0 1) := by
    intro q ⟨hq0, hq1⟩
    simp only [Pi.inf_apply, zero_mul, zero_add, add_zero]
    rcases hq0.eq_or_lt with h | h
    · subst h; simp [revenueCurve]
    by_cases hqH : q ≤ 1 / H
    · have hset : {p | q ≤ (cappedEqualRevenueLaw H).real (Ici p)} = Iic H := by
        ext p
        simp only [mem_ofPred_eq, mem_Iic, hsurv]
        split_ifs with h1 h2
        · exact ⟨fun _ => h1.trans hH, fun _ => hq1⟩
        · refine ⟨fun _ => h2, fun _ => hqH.trans ?_⟩
          exact one_div_le_one_div_of_le (by linarith [not_le.mp h1]) h2
        · exact ⟨fun h' => absurd h' (not_le.mpr h), fun h' => absurd h' h2⟩
      rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic hset]
      have : q * H ≤ 1 := by rwa [le_div_iff₀ hH0] at hqH
      rw [min_eq_left (by linarith), mul_comm]
    · rw [not_le] at hqH
      have hqinv : 1 / q < H := by
        rw [div_lt_iff₀ h]; rw [div_lt_iff₀ hH0] at hqH; linarith
      have hset : {p | q ≤ (cappedEqualRevenueLaw H).real (Ici p)} = Iic (1 / q) := by
        ext p
        simp only [mem_ofPred_eq, mem_Iic, hsurv]
        split_ifs with h1 h2
        · exact ⟨fun _ => h1.trans (by rw [le_div_iff₀ h]; linarith), fun _ => hq1⟩
        · rw [le_div_iff₀ (by linarith [not_le.mp h1] : (0 : ℝ) < p),
            le_div_iff₀ h, mul_comm]
        · refine ⟨fun h' => absurd h' (not_le.mpr h), fun h' => ?_⟩
          exact absurd (h'.trans hqinv.le) h2
      rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic hset]
      have : 1 ≤ H * q := by rw [div_lt_iff₀ hH0] at hqH; linarith
      rw [min_eq_right this]
      field_simp
  exact ((concaveOn_affine (convex_Icc 0 1) H 0).inf
    (concaveOn_affine (convex_Icc 0 1) 0 1)).congr hcurve

/-- **For a cap `H ≥ 1`, the capped equal-revenue law is regular.** -/
theorem isRegular_cappedEqualRevenueLaw (hH : 1 ≤ H) : IsRegular (cappedEqualRevenueLaw H) :=
  (concaveOn_revenueCurve_cappedEqualRevenueLaw hH).subset Ioc_subset_Icc_self (convex_Ioc 0 1)

end Law

/-! ## The two-bidder instance -/

/-- Bidder `0`: capped equal-revenue with cap `H`; bidder `1`: deterministic value `1`. -/
noncomputable def cappedEqualRevenueLaws (H : ℝ) : Fin 2 → Measure ℝ :=
  ![cappedEqualRevenueLaw H, Measure.dirac 1]

instance (H : ℝ) (i : Fin 2) : IsProbabilityMeasure (cappedEqualRevenueLaws H i) := by
  fin_cases i
  · simp only [cappedEqualRevenueLaws, Fin.zero_eta, Matrix.cons_val_zero]; infer_instance
  · simp only [cappedEqualRevenueLaws, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    infer_instance

theorem isRegular_cappedEqualRevenueLaws {H : ℝ} (hH : 1 ≤ H) (i : Fin 2) :
    IsRegular (cappedEqualRevenueLaws H i) := by
  fin_cases i
  · exact isRegular_cappedEqualRevenueLaw hH
  · exact isRegular_dirac 1

/-- Prices of the finite discriminating offers: `H` to bidder `0`, then `1` to bidder `1`.
Jin et al., Example 4, instead post the price `∞` to the first buyer and then `1`, a limiting
convention for their uncapped law; here the first price is the finite cap `H`. -/
noncomputable def cappedEqualRevenueOffers (H : ℝ) : Fin 2 → ℝ := ![H, 1]

/-- **For a cap `H ≥ 1`, the discriminating offers earn `2 - 1 / H` in expectation**: offering
`H` to bidder `0` and then `1` to bidder `1` (`sequentialPostedPrice` in index order).
In Example 4 of Jin, Lu, Tang and Xiao (§5), the first buyer is uncapped and the limiting
offers `(∞, 1)` give the sequential benchmark `2`. Here the first offer is the finite cap `H`. -/
theorem cappedEqualRevenue_offerRevenue {H : ℝ} (hH : 1 ≤ H) :
    sequentialPostedPriceRevenue (cappedEqualRevenueLaws H) 1 (cappedEqualRevenueOffers H) =
      2 - 1 / H := by
  have hH0 : 0 < H := by linarith
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, cappedEqualRevenueOffers,
    cappedEqualRevenueLaws, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, lt_self_iff_false, ite_false, Fin.zero_lt_one, ite_true,
    not_lt_zero, mul_one, one_mul]
  rw [cappedEqualRevenueLaw_real_Ici hH le_rfl, cappedEqualRevenueLaw_real_Iio_of_mem hH le_rfl]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  field_simp
  ring

/-- For every real cap `H` and every real price `p`, the anonymous price `p` earns at most `1`.
Jin, Lu, Tang and Xiao (§1 and §2.2) use nonnegative anonymous prices; this bound also covers
`p < 0`. -/
theorem cappedEqualRevenue_anonymousRevenue_le (H p : ℝ) :
    ∫ b, anonymousReceipt p b ∂Measure.pi (cappedEqualRevenueLaws H) ≤ 1 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  by_cases hp1 : p ≤ 1
  · have : (Measure.dirac (1 : ℝ)).real (Iio p) = 0 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, not_lt.mpr hp1]
    rw [this]; simpa using hp1
  · rw [not_le] at hp1
    have hd : (Measure.dirac (1 : ℝ)).real (Iio p) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, hp1]
    rw [hd, mul_one]
    by_cases hpH : p ≤ H
    · rw [cappedEqualRevenueLaw_real_Iio_of_mem hp1.le hpH]
      have : p * (1 - (1 - 1 / p)) = 1 := by field_simp; ring
      rw [this]
    · rw [cappedEqualRevenueLaw_real_Iio_of_lt (not_le.mp hpH)]; simp

/-- For a cap `H ≥ 1`, the anonymous price `1` earns exactly `1`. -/
theorem cappedEqualRevenue_anonymousRevenue_one {H : ℝ} (hH : 1 ≤ H) :
    ∫ b, anonymousReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws H) = 1 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_le_one hH le_rfl]
  simp

theorem ae_cappedEqualRevenueLaws {H : ℝ} (hH : 1 ≤ H) :
    ∀ᵐ b ∂Measure.pi (cappedEqualRevenueLaws H), b 0 ∈ Icc 1 H ∧ b 1 = 1 := by
  have h := ae_forall_mem_of_ae (cappedEqualRevenueLaws H) (s := ![Icc 1 H, {1}]) (by
    intro i
    fin_cases i
    · exact ae_cappedEqualRevenueLaw_mem hH
    · simp only [cappedEqualRevenueLaws, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact (ae_dirac_iff (measurableSet_singleton 1)).mpr rfl)
  filter_upwards [h] with b hb
  exact ⟨by simpa using hb 0, by simpa using hb 1⟩

/-- For a cap `H ≥ 1`, the second-highest value is almost surely at most `1`: bidder `1`'s value
is `1`. -/
theorem cappedEqualRevenue_secondHighestBid_le {H : ℝ} (hH : 1 ≤ H) :
    ∀ᵐ b ∂Measure.pi (cappedEqualRevenueLaws H), secondHighestBid b ≤ 1 := by
  filter_upwards [ae_cappedEqualRevenueLaws hH] with b hb
  refine secondHighestBid_le_of_forall_ne zero_le_one 0 fun j hj => ?_
  have : j = 1 := by fin_cases j <;> simp_all
  rw [this, hb.2]

/-- **For a cap `H ≥ 1`, every anonymous reserve `r ≥ 0` earns at most `1`**, computed under the
actual laws (competition between the two bidders is included). -/
theorem cappedEqualRevenue_reserveRevenue_le {H : ℝ} (hH : 1 ≤ H) {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi (cappedEqualRevenueLaws H) ≤ 1 := by
  have hprice := cappedEqualRevenue_secondHighestBid_le hH
  by_cases hr : r ≤ 1
  · calc ∫ b, reserveReceipt r b ∂Measure.pi (cappedEqualRevenueLaws H)
        ≤ ∫ _, (1 : ℝ) ∂Measure.pi (cappedEqualRevenueLaws H) := by
          refine integral_mono_ae (integrable_reserveReceipt_of_secondHighestBid_le _ hprice hr0)
            (integrable_const 1) ?_
          filter_upwards [hprice] with b hb
          rw [reserveReceipt_eq_ite hr0]
          split_ifs
          · exact max_le hr hb
          · exact zero_le_one
      _ = 1 := by simp
  · rw [not_le] at hr
    rw [integral_reserveReceipt_of_secondHighestBid_le _ hprice (by linarith) hr.le,
      Fin.prod_univ_two]
    simp only [cappedEqualRevenueLaws, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    have hd : (Measure.dirac (1 : ℝ)).real (Iio r) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, hr]
    rw [hd, mul_one]
    by_cases hrH : r ≤ H
    · rw [cappedEqualRevenueLaw_real_Iio_of_mem hr.le hrH]
      have : r * (1 - (1 - 1 / r)) = 1 := by field_simp; ring
      rw [this]
    · rw [cappedEqualRevenueLaw_real_Iio_of_lt (not_le.mp hrH)]; simp

/-- **For a cap `H ≥ 1`, the reserve `1` earns exactly `1`.** -/
theorem cappedEqualRevenue_reserveRevenue_one {H : ℝ} (hH : 1 ≤ H) :
    ∫ b, reserveReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws H) = 1 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le _
    (cappedEqualRevenue_secondHighestBid_le hH) one_pos le_rfl, Fin.prod_univ_two]
  simp only [cappedEqualRevenueLaws, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_le_one hH le_rfl]
  simp

/-! ## The factor and its limit -/

/-- **Cross-multiplied gap.** For a cap `H ≥ 1`, the discriminating offers earn at least
`2 - 1 / H` times the revenue of every anonymous price `p` and of every anonymous reserve `r ≥ 0`.
Jin, Lu, Tang and Xiao (§1 and §2.2) use nonnegative prices and reserves. In their Example 4
(§5), the uncapped equal-revenue buyer and a buyer worth `1` give `AR = AP = 1` and `SPM = 2`
with the limiting offers `(∞, 1)`. Here `(H, 1)` are finite offers and `p` may be negative. -/
theorem cappedEqualRevenue_gap {H : ℝ} (hH : 1 ≤ H) :
    (∀ p, (2 - 1 / H) * ∫ b, anonymousReceipt p b ∂Measure.pi (cappedEqualRevenueLaws H) ≤
      sequentialPostedPriceRevenue (cappedEqualRevenueLaws H) 1 (cappedEqualRevenueOffers H)) ∧
    (∀ r, 0 ≤ r →
      (2 - 1 / H) * ∫ b, reserveReceipt r b ∂Measure.pi (cappedEqualRevenueLaws H) ≤
        sequentialPostedPriceRevenue (cappedEqualRevenueLaws H) 1
          (cappedEqualRevenueOffers H)) := by
  have hc : 0 ≤ 2 - 1 / H := by
    have : 1 / H ≤ 1 := by rw [div_le_one (by linarith)]; exact hH
    linarith
  rw [cappedEqualRevenue_offerRevenue hH]
  refine ⟨fun p => ?_, fun r hr => ?_⟩
  · calc (2 - 1 / H) * _ ≤ (2 - 1 / H) * 1 :=
          mul_le_mul_of_nonneg_left (cappedEqualRevenue_anonymousRevenue_le H p) hc
      _ = 2 - 1 / H := mul_one _
  · calc (2 - 1 / H) * _ ≤ (2 - 1 / H) * 1 :=
          mul_le_mul_of_nonneg_left (cappedEqualRevenue_reserveRevenue_le hH hr) hc
      _ = 2 - 1 / H := mul_one _

/-- **The instance.** For every cap `H ≥ 1`, both laws are regular, the discriminating offers
(`sequentialPostedPrice` in index order) are DSIC and individually rational with expected
revenue `2 - 1 / H`. The greatest revenue over all real anonymous prices and the greatest revenue
over anonymous reserves `r ≥ 0` are each `1`. The statement gives the values, not the maximizers;
`cappedEqualRevenue_anonymousRevenue_one` and `cappedEqualRevenue_reserveRevenue_one` identify
price `1` and reserve `1` as witnesses. Jin, Lu, Tang and Xiao (§1 and §2.2) use nonnegative
prices and reserves. Their Example 4 (§5) pairs an uncapped equal-revenue buyer with a buyer
worth `1`, giving `AR = AP = 1` and `SPM = 2` with the limiting offers `(∞, 1)`. Here the offers
`(H, 1)` are finite and the common-price bound includes negative prices. -/
theorem cappedEqualRevenue_instance {H : ℝ} (hH : 1 ≤ H) :
    (∀ i, IsRegular (cappedEqualRevenueLaws H i)) ∧
    (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).IsDSIC ∧
    (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).IsIndividuallyRational ∧
    sequentialPostedPriceRevenue (cappedEqualRevenueLaws H) 1 (cappedEqualRevenueOffers H) =
      2 - 1 / H ∧
    IsGreatest (range fun p => ∫ b, anonymousReceipt p b ∂Measure.pi (cappedEqualRevenueLaws H))
      1 ∧
    IsGreatest
      ((fun r => ∫ b, reserveReceipt r b ∂Measure.pi (cappedEqualRevenueLaws H)) '' Ici 0) 1 :=
  ⟨isRegular_cappedEqualRevenueLaws hH, sequentialPostedPrice_isDSIC _ _,
    sequentialPostedPrice_isIndividuallyRational _ _, cappedEqualRevenue_offerRevenue hH,
    ⟨⟨1, cappedEqualRevenue_anonymousRevenue_one hH⟩, by
      rintro _ ⟨p, rfl⟩; exact cappedEqualRevenue_anonymousRevenue_le H p⟩,
    ⟨⟨1, mem_Ici.mpr zero_le_one, cappedEqualRevenue_reserveRevenue_one hH⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact cappedEqualRevenue_reserveRevenue_le hH hr⟩⟩

/-- **The instance in the public benchmarks.** For a cap `H ≥ 1`, the anonymous pricing
benchmark is exactly `1` and the sequential posted-price benchmark is at least `2 - 1 / H`. -/
theorem cappedEqualRevenue_benchmarks {H : ℝ} (hH : 1 ≤ H) :
    anonymousPricingBenchmark (cappedEqualRevenueLaws H) = 1 ∧
      ENNReal.ofReal (2 - 1 / H) ≤ sequentialPostedPriceBenchmark (cappedEqualRevenueLaws H) := by
  constructor
  · refine le_antisymm ((anonymousPricingBenchmark_le_iff _).mpr fun p _ => ?_) ?_
    · exact (ENNReal.ofReal_le_ofReal (cappedEqualRevenue_anonymousRevenue_le H p)).trans
        ENNReal.ofReal_one.le
    · have := ofReal_integral_anonymousReceipt_le_benchmark (cappedEqualRevenueLaws H)
        (p := 1) zero_le_one
      rwa [cappedEqualRevenue_anonymousRevenue_one hH, ENNReal.ofReal_one] at this
  · have hp : ∀ i, 0 ≤ cappedEqualRevenueOffers H i := by
      intro i
      fin_cases i
      · exact zero_le_one.trans hH
      · exact zero_le_one
    rw [← cappedEqualRevenue_offerRevenue hH]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ 1 hp).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1)

/-- **The exact benchmarks of the instance.** For a cap `H ≥ 1`, the anonymous pricing benchmark
and the anonymous reserve benchmark are both exactly `1`, and the sequential posted-price
benchmark is at least `2 - 1 / H`. -/
theorem cappedEqualRevenue_exact_benchmarks {H : ℝ} (hH : 1 ≤ H) :
    anonymousPricingBenchmark (cappedEqualRevenueLaws H) = 1 ∧
      anonymousReserveBenchmark (cappedEqualRevenueLaws H) = 1 ∧
      ENNReal.ofReal (2 - 1 / H) ≤ sequentialPostedPriceBenchmark (cappedEqualRevenueLaws H) := by
  have hprice := cappedEqualRevenue_secondHighestBid_le hH
  obtain ⟨hAP, hSPM⟩ := cappedEqualRevenue_benchmarks hH
  refine ⟨hAP, le_antisymm ?_ ?_, hSPM⟩
  · rw [← ENNReal.ofReal_one]
    exact anonymousReserveBenchmark_le_ofReal _ hprice fun r hr =>
      cappedEqualRevenue_reserveRevenue_le hH hr
  · have := ofReal_integral_reserveReceipt_le_benchmark (cappedEqualRevenueLaws H) (r := 1)
      zero_le_one
    rwa [cappedEqualRevenue_reserveRevenue_one hH, ENNReal.ofReal_one] at this

/-- The number `2 - 1 / H` is below `2` for every `H > 0`. This is a numerical inequality: the
expression is the exhibited offers' ratio to the best anonymous price only for caps `H ≥ 1`
(`cappedEqualRevenue_offerRevenue`). For `0 < H < 1` it is not: at `H = 1 / 2` the offers earn
`1 / 2` and the price `1` earns `1`. -/
theorem cappedEqualRevenue_ratio_lt_two {H : ℝ} (hH : 0 < H) : 2 - 1 / H < 2 := by
  have : 0 < 1 / H := by positivity
  linarith

/-- The factor `2 - 1 / H` tends to `2` as `H → ∞`; by `cappedEqualRevenue_ratio_lt_two` no
positive cap attains `2`. -/
theorem cappedEqualRevenue_ratio_tendsto :
    Tendsto (fun H : ℝ => 2 - 1 / H) atTop (𝓝 2) := by
  have h : Tendsto (fun H : ℝ => 1 / H) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h

/-- For every `c < 2` some cap `H ≥ 1` has factor `2 - 1 / H` above `c`. -/
theorem exists_cappedEqualRevenue_gt {c : ℝ} (hc : c < 2) :
    ∃ H, 1 ≤ H ∧ c < 2 - 1 / H := by
  refine ⟨max 1 (2 / (2 - c)), le_max_left _ _, ?_⟩
  have hpos : 0 < 2 - c := by linarith
  have hH : 2 / (2 - c) ≤ max 1 (2 / (2 - c)) := le_max_right _ _
  have hH0 : 0 < max 1 (2 / (2 - c)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 1 / max 1 (2 / (2 - c)) ≤ (2 - c) / 2 := by
    rw [div_le_div_iff₀ hH0 (by norm_num)]
    rw [div_le_iff₀ hpos] at hH
    linarith
  linarith

/-- Worked case `H = 4`: the top atom has mass `1 / 4` and the offers earn `7 / 4`. -/
theorem cappedEqualRevenue_four :
    (cappedEqualRevenueLaw 4).real {4} = 1 / 4 ∧
    sequentialPostedPriceRevenue (cappedEqualRevenueLaws 4) 1 (cappedEqualRevenueOffers 4) =
      7 / 4 := by
  refine ⟨cappedEqualRevenueLaw_real_singleton (by norm_num), ?_⟩
  rw [cappedEqualRevenue_offerRevenue (by norm_num)]
  norm_num

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
