/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
public import MathlibExt.GameTheory.MechanismDesign.MeasurableSellingMechanism

/-!
# Finite-support revenue equals bounded-menu revenue

For one additive buyer, an expected allocation is the vector of item marginals in `[0,1]`.
Every feasible lottery has such marginals, and any vector in this box is feasible: independently
allocate each good with its specified probability. This concerns allocation randomness, not
independence of the buyer's values.

Take the outcomes reported at supported types whose transfers are nonnegative, and add opt-out.
Incentive compatibility and individual rationality make each retained type's own outcome a
utility maximizer in this menu. Seller-favored ties can raise payments. A type originally paid
a subsidy cannot lower its payment when all remaining prices are nonnegative.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

/-- Expected value for a single additive buyer, as a function of feasible item marginals. -/
@[expose] def additiveValue {ι : Type*} [Fintype ι]
    (v : Valuation ι) (a : ι → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ i, (a i : ℝ) * (v i : ℝ)

private theorem additiveValue_nonneg {ι : Type*} [Fintype ι]
    (v : Valuation ι) (a : ι → Set.Icc (0 : ℝ) 1) :
    0 ≤ additiveValue v a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (a i).property.1 (NNReal.coe_nonneg _)

private noncomputable def offerAt {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι)))
    (v : Valuation ι) : Offer ι where
  allocation i := Real.toNNReal (M.alloc v i)
  allocation_le_one i := by
    simpa only [← Real.toNNReal_one] using Real.toNNReal_mono (M.alloc v i).property.2
  price := Real.toNNReal (M.payment v)

private theorem utility_offerAt {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι)))
    (v r : Valuation ι) (hr : 0 ≤ M.payment r) :
    utility v (some (offerAt M r)) = additiveValue v (M.alloc r) - M.payment r := by
  simp [utility, offerAt, additiveValue, hr, (M.alloc r _).property.1]

private theorem measurableSet_select_eq {ι : Type*} [Fintype ι]
    (M : Menu ι) (c : Option (Offer ι)) :
    MeasurableSet {v | M.select v = c} := by
  cases c with
  | some e => exact M.measurable_fiber e
  | none =>
    have he : {v | M.select v = none} = (⋃ e : ↥M.offers, {v | M.select v = some ↑e})ᶜ := by
      ext v
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      have hv := (M.isChoice v).1
      cases hs : M.select v with
      | none => simp
      | some e =>
        rw [hs] at hv
        simp only [reduceCtorEq, Option.some.injEq, false_iff, not_not]
        exact ⟨⟨e, hv⟩, rfl⟩
    rw [he]
    exact (MeasurableSet.iUnion fun e : ↥M.offers => M.measurable_fiber (↑e)).compl

private theorem measurable_select_comp {ι : Type*} [Fintype ι]
    (M : Menu ι) {β : Type*} [MeasurableSpace β]
    (f : Option (Offer ι) → β) : Measurable (fun v => f (M.select v)) := by
  classical
  intro S _
  let tag : Option ↥M.offers → Option (Offer ι) := Option.map Subtype.val
  have he : (fun v => f (M.select v)) ⁻¹' S =
      ⋃ c : Option ↥M.offers, if f (tag c) ∈ S then {v | M.select v = tag c} else ∅ := by
    ext v
    simp only [mem_preimage, mem_iUnion]
    have htag : ∃ c, tag c = M.select v := by
      have hc := (M.isChoice v).1
      cases hs : M.select v with
      | none => exact ⟨none, rfl⟩
      | some e =>
        rw [hs] at hc
        exact ⟨some ⟨e, hc⟩, rfl⟩
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := htag
      exact ⟨c, by simp [hc, hv]⟩
    · rintro ⟨c, hc⟩
      split at hc
      · exact (show M.select v = tag c from hc) ▸ ‹f (tag c) ∈ S›
      · exact False.elim hc
  rw [he]
  apply MeasurableSet.iUnion
  intro c
  split
  · exact measurableSet_select_eq M _
  · exact MeasurableSet.empty

private def allocOf {ι : Type*} [Fintype ι] (c : Option (Offer ι)) (i : ι) : Set.Icc (0 : ℝ) 1 :=
  match c with
  | none => ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  | some e => ⟨e.allocation i, ⟨NNReal.coe_nonneg _, by exact_mod_cast e.allocation_le_one i⟩⟩

private theorem utility_eq_value_sub_price {ι : Type*} [Fintype ι]
    (v : Valuation ι) (c : Option (Offer ι)) :
    utility v c = additiveValue v (allocOf c) - (price c : ℝ) := by
  cases c <;> simp [utility, additiveValue, price, allocOf]

/-- Running a realized menu on the reported type is a measurable truthful IR direct rule. -/
noncomputable def Menu.toMeasurableSellingMechanism {ι : Type*} [Fintype ι] (M : Menu ι) :
    MeasurableSellingMechanism (additiveValue (ι := ι)) where
  alloc v := allocOf (M.select v)
  payment v := price (M.select v)
  measurable_alloc := measurable_select_comp M allocOf
  measurable_payment := measurable_select_comp M (fun c => (price c : ℝ))
  dsic v r := by
    simp only [← utility_eq_value_sub_price]
    exact ((M.isChoice v).2 _ (M.isChoice r).1).1
  ir v := by
    simp only [← utility_eq_value_sub_price]
    exact ((M.isChoice v).2 none trivial).1

/-- The direct implementation allocates the chosen item marginal, or zero when opting out. -/
theorem Menu.toMeasurableSellingMechanism_alloc {ι : Type*} [Fintype ι]
    (M : Menu ι) (v : Valuation ι) (i : ι) :
    (M.toMeasurableSellingMechanism.alloc v i : ℝ) =
      (match M.select v with
      | none => 0
      | some e => (e.allocation i : ℝ)) := by
  cases h : M.select v <;> simp [Menu.toMeasurableSellingMechanism, allocOf, h]

/-- The direct implementation charges exactly the selected menu price. -/
@[simp] theorem Menu.toMeasurableSellingMechanism_payment {ι : Type*} [Fintype ι]
    (M : Menu ι) (v : Valuation ι) :
    M.toMeasurableSellingMechanism.payment v = (price (M.select v) : ℝ) := by
  unfold Menu.toMeasurableSellingMechanism
  rfl

/-- The direct implementation preserves the menu's nonnegative revenue. -/
theorem Menu.toMeasurableSellingMechanism_positiveRevenue {ι : Type*} [Fintype ι]
    (M : Menu ι) (μ : Measure (Valuation ι)) :
    M.toMeasurableSellingMechanism.positiveRevenue μ = M.revenue μ := by
  apply lintegral_congr
  intro v
  simp

/-- The direct implementation has no subsidies, so it preserves actual signed revenue. -/
theorem Menu.toMeasurableSellingMechanism_expectedRevenue {ι : Type*} [Fintype ι]
    (M : Menu ι) (μ : Measure (Valuation ι)) :
    M.toMeasurableSellingMechanism.expectedRevenue μ = (M.revenue μ : EReal) := by
  rw [MeasurableSellingMechanism.expectedRevenue_eq_of_payment_nonneg _ _ (by simp),
    M.toMeasurableSellingMechanism_positiveRevenue]

open scoped Classical in
private noncomputable def supportOffers {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι)) :
    Finset (Offer ι) :=
  ((support.filter fun v => 0 ≤ M.payment v).image (offerAt M)).erase outsideOffer

private theorem utility_le_truthful_of_available {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι))
    (v : Valuation ι) {c : Option (Offer ι)} (hc : Available (supportOffers M support) c) :
    utility v c ≤ additiveValue v (M.alloc v) - M.payment v := by
  classical
  cases c with
  | none => exact M.ir v
  | some e =>
    change e ∈ supportOffers M support at hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hc).2
    rw [utility_offerAt M v r (Finset.mem_filter.mp hr).2]
    exact M.dsic v r

private theorem exists_own_alternative {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι))
    {v : Valuation ι} (hv : v ∈ support) (hp : 0 ≤ M.payment v) :
    ∃ c, Available (supportOffers M support) c ∧
      utility v c = additiveValue v (M.alloc v) - M.payment v ∧ (price c : ℝ) = M.payment v := by
  classical
  have hu := utility_offerAt M v v hp
  have hprice : (price (some (offerAt M v)) : ℝ) = M.payment v := by
    simp [price, offerAt, hp]
  by_cases he : offerAt M v = outsideOffer
  · rw [he, utility_outsideOffer] at hu
    rw [he] at hprice
    exact ⟨none, trivial, hu, hprice⟩
  · have ha : Available (supportOffers M support) (some (offerAt M v)) :=
      Finset.mem_erase.mpr ⟨he, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hp⟩, rfl⟩⟩
    exact ⟨some (offerAt M v), ha, hu, hprice⟩

private theorem payment_le_selected_price {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι))
    (N : Menu ι) (hN : N.offers = supportOffers M support) {v : Valuation ι} (hv : v ∈ support) :
    M.payment v ≤ (price (N.select v) : ℝ) := by
  by_cases hp : 0 ≤ M.payment v
  · obtain ⟨c, hc, huc, hpc⟩ := exists_own_alternative M support hv hp
    have hc' := (N.isChoice v).2 c (hN ▸ hc)
    have hb := utility_le_truthful_of_available M support v (hN ▸ (N.isChoice v).1)
    have he := hc'.1.antisymm (hb.trans_eq huc.symm)
    rw [← hpc]
    exact_mod_cast hc'.2 he
  · exact (le_of_not_ge hp).trans (NNReal.coe_nonneg _)

private theorem supportOffers_card_le {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι)) :
    (supportOffers M support).card ≤ support.card := by
  classical
  unfold supportOffers
  exact (Finset.card_erase_le).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))

/-- For any measurable, truthful, individually rational direct rule for one additive buyer
and any finite set `S` of types, a realized menu with at most `S.card` non-outside offers
weakly increases the payment of each type in `S`. The direct rule may have infinite range
and negative transfers. The menu's seller-favored selector is measurable on the full report
space, not only on `S`. -/
theorem exists_menu_dominating_payment_on {ι : Type*} [Fintype ι]
    (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (support : Finset (Valuation ι)) :
    ∃ N : Menu ι, N.offers.card ≤ support.card ∧
      ∀ v ∈ support, M.payment v ≤ (price (N.select v) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_menu_with_offers (supportOffers M support)
  exact ⟨N, hN ▸ supportOffers_card_le M support, fun _ hv =>
    payment_le_selected_price M support N hN hv⟩

/-- If a measure is concentrated on a finite set `S` of types for one additive buyer,
the supremum of positive-part revenues over all measurable, truthful, individually rational
direct rules equals the supremum over menus with at most `S.card` non-outside offers.
The direct rules have no menu-size restriction. No independence is needed. -/
theorem optimalRevenue_eq_menuRevenue_of_ae_mem {ι : Type*} [Fintype ι] (μ : Measure (Valuation ι))
    (support : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ support) :
    MeasurableSellingMechanism.optimalRevenue additiveValue μ = menuRevenue μ support.card := by
  apply le_antisymm
  · refine iSup_le fun M => ?_
    obtain ⟨N, hN, hpay⟩ := exists_menu_dominating_payment_on M support
    refine le_trans (b := N.revenue μ) ?_ (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
    apply lintegral_mono_ae
    filter_upwards [hμ] with v hv
    simpa using ENNReal.ofReal_le_ofReal (hpay v hv)
  · refine iSup_le fun N => iSup_le fun _ => ?_
    rw [← N.toMeasurableSellingMechanism_positiveRevenue]
    exact le_iSup (fun M : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
      M.positiveRevenue μ) N.toMeasurableSellingMechanism

/-- If a measure is concentrated on a finite set `S` of types for one additive buyer,
the supremum of signed revenues over all measurable, truthful, individually rational direct
rules equals the supremum over menus with at most `S.card` non-outside offers.
Signed revenue is the `EReal` difference of the integrals of the positive and negative parts,
with `⊤ - ⊤ = ⊥` when both are infinite. The equality concerns suprema, not attainment or
payment equality for individual rules. -/
theorem iSup_expectedRevenue_eq_menuRevenue_of_ae_mem {ι : Type*} [Fintype ι]
    (μ : Measure (Valuation ι))
    (support : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ support) :
    (⨆ M : MeasurableSellingMechanism (additiveValue (ι := ι)), M.expectedRevenue μ) =
      (menuRevenue μ support.card : EReal) := by
  rw [← MeasurableSellingMechanism.coe_optimalRevenue μ 0 (by simp [additiveValue])
    additiveValue_nonneg (allocOf none)]
  rw [optimalRevenue_eq_menuRevenue_of_ae_mem μ support hμ]

/-- If a measure is concentrated on a finite set `S` of types for one additive buyer,
the supremum of positive-part revenues over measurable, truthful, individually rational direct
rules with no menu-size restriction is at most `S.card` times the supremal posted-price revenue
for the grand bundle. -/
theorem optimalRevenue_le_card_mul_bundleRevenue {ι : Type*} [Fintype ι] (μ : Measure (Valuation ι))
    (support : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ support) :
    MeasurableSellingMechanism.optimalRevenue additiveValue μ ≤
      (support.card : ℝ≥0∞) * bundleRevenue μ := by
  rw [optimalRevenue_eq_menuRevenue_of_ae_mem μ support hμ]
  exact menuRevenue_le μ support.card

end MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
