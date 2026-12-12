/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
import MathlibExt.GameTheory.MechanismDesign.InterimOfDominant
import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

@[expose] public section

/-! # Two conventions for the second-price auction with a reserve

`SingleItemPricing.reserveAllocation r` sells to the highest bidder `vickreyWinner b` when that
bid is **at least** `r`, at the price `max r (vickreyPrice b)`; these are the allocation and
payment of `PersonalizedReserve.lazyReserve` with the common reserve `r`.
`SingleItemReserveAuction.reserveAlloc r` sells only when the highest bid is **strictly above**
`r` (a report equal to `r` has score `0` and does not sell), and charges Myerson's payment.
Both break ties between equal highest bids by the least index.

* Off the boundary, the two auctions agree at the profile: for every real reserve `r`, if the
  highest bid is not `r`, the allocations agree (`reserveAlloc_eq_reserveAllocation`), and for a
  nonnegative reserve and nonnegative bids the payments agree too
  (`reservePay_eq_reservePayment`). No payment identity is claimed for a negative reserve or
  negative bids.
* On the boundary the allocations differ for every real `r`: when the highest bid equals `r`,
  the first sells to `vickreyWinner b` and the second withholds
  (`reserveAllocation_of_winner_eq`, `reserveAlloc_of_winner_eq`). For a nonnegative reserve the
  first charges the winner `r` (`reservePayment_of_winner_eq`), and with nonnegative bids as well
  the second charges nothing (`reservePay_of_winner_eq`); so the charges differ when `r > 0` and
  are both `0` when `r = 0`. No identity is claimed at the boundary.
* Under independent values with continuous, strictly positive densities of mass one on
  `[0, h i]`, `h i > 0`, possibly different for each bidder, the at-least-`r` auction belongs
  to the benchmark class `IsFeasibleBICIR` of `SingleItemOptimalAuction` for every nonnegative
  reserve (`isFeasibleBICIR_reservePayment`): measurable allocations feasible at every profile,
  payments integrable jointly and at every legal fixed own report, Bayesian incentive
  compatibility and interim individual rationality. The last two integrate the
  dominant-strategy incentive compatibility and ex-post individual rationality of the
  common-reserve auction (`PersonalizedReserve.lazyReserve_const_isDSIC`,
  `PersonalizedReserve.eagerReserve_isIndividuallyRational`) with
  `QuasilinearMechanism.isIncentiveCompatibleOn_interim_of_isDSIC` and
  `QuasilinearMechanism.truthfulUtility_interim_nonneg_of_isIndividuallyRational`.
* Under the same product law the boundary is a null event (`ae_winner_ne`), so for a
  nonnegative reserve the two auctions agree almost surely (`ae_reservePay_eq_reservePayment`)
  and raise the same expected revenue (`integral_sum_reservePay_eq_reservePayment`). Nothing is
  claimed for laws with atoms or correlation.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemReserveBridge

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction

section Pointwise

variable {n : ℕ} [Nonempty (Fin n)]

/- The reserve auction's winner is `vickreyWinner b`, provided its bid exceeds `r`. -/
private theorem isScoreWinner_iff (r : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    IsScoreWinner (fun j => reserveScore r j (b j)) i ↔ r < b i ∧ vickreyWinner b = i := by
  rw [vickreyWinner_eq_iff]
  simp only [IsScoreWinner, reserveScore, sub_pos, sub_le_sub_iff_right, sub_lt_sub_iff_right]

/-- **Agreement off the boundary (allocation).** For every real reserve `r` and every profile
whose highest bid is not `r`, the reserve auction that sells strictly above `r` and the one that
sells at `r` or above allocate alike. -/
theorem reserveAlloc_eq_reserveAllocation {r : ℝ} {b : Fin n → ℝ}
    (hb : b (vickreyWinner b) ≠ r) :
    reserveAlloc r b = SingleItemPricing.reserveAllocation r b := by
  funext i
  have hwin := isScoreWinner_iff r b i
  change scoreWinAlloc _ i = _
  unfold SingleItemPricing.reserveAllocation
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · rw [ite_eq_right (not_le.2 hlt), Pi.zero_apply]
    exact scoreWinAlloc_of_not_isScoreWinner fun h => by
      obtain ⟨h1, h2⟩ := hwin.1 h
      rw [h2] at hlt
      exact absurd (h1.trans hlt) (lt_irrefl r)
  · rw [ite_eq_left hgt.le]
    by_cases hi : vickreyWinner b = i
    · subst hi
      rw [Pi.single_eq_same]
      exact scoreWinAlloc_of_isScoreWinner (hwin.2 ⟨hgt, rfl⟩)
    · rw [Pi.single_eq_of_ne (Ne.symm hi)]
      exact scoreWinAlloc_of_not_isScoreWinner fun h => hi (hwin.1 h).2

/- For a nonnegative reserve, the reserve price faced by the winner is
`max r (vickreyPrice b)`. -/
private theorem reservePrice_vickreyWinner {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) :
    reservePrice r b (vickreyWinner b) = max r (vickreyPrice b) := by
  unfold reservePrice vickreyPrice
  set s := Finset.univ.erase (vickreyWinner b)
  refine le_antisymm ((Finset.fold_max_le _).2 ⟨le_max_left _ _, fun x hx => ?_⟩)
    (max_le ((Finset.le_fold_max _).2 (Or.inl le_rfl)) ?_)
  · have hne : (s.image b).Nonempty := ⟨b x, Finset.mem_image_of_mem b hx⟩
    rw [dite_eq_left hne]
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem b hx)).trans (le_max_right _ _)
  · split_ifs with hne
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
      rw [← hxe]
      exact (Finset.le_fold_max _).2 (Or.inr ⟨x, hx, le_rfl⟩)
    · exact hr.trans ((Finset.le_fold_max _).2 (Or.inl le_rfl))

/-- **Agreement off the boundary (payment).** For a nonnegative reserve and nonnegative bids
whose highest bid is not `r`, Myerson's payment of the reserve auction is the second-price
payment with reserve. -/
theorem reservePay_eq_reservePayment {r : ℝ} (hr : 0 ≤ r) {b : Fin n → ℝ}
    (hb0 : ∀ j, 0 ≤ b j) (hb : b (vickreyWinner b) ≠ r) :
    reservePay r b = SingleItemPricing.reservePayment r b := by
  funext i
  rw [reservePay_eq_reservePrice_mul hr b i (hb0 i), reserveAlloc_eq_reserveAllocation hb]
  unfold SingleItemPricing.reserveAllocation SingleItemPricing.reservePayment
  split_ifs with h
  · by_cases hi : vickreyWinner b = i
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, reservePrice_vickreyWinner hr]
    · rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
  · simp

/-- **On the boundary the conventions differ (strict reserve).** When the highest bid equals
`r`, the reserve auction of `SingleItemReserveAuction` withholds the item. -/
theorem reserveAlloc_of_winner_eq {r : ℝ} {b : Fin n → ℝ} (hb : b (vickreyWinner b) = r) :
    reserveAlloc r b = 0 := by
  funext i
  exact scoreWinAlloc_of_not_isScoreWinner fun h => by
    obtain ⟨h1, h2⟩ := (isScoreWinner_iff r b i).1 h
    rw [← h2, hb] at h1
    exact lt_irrefl r h1

/-- **On the boundary the conventions differ (weak reserve).** When the highest bid equals
`r`, `SingleItemPricing.reserveAllocation` sells to `vickreyWinner b`. -/
theorem reserveAllocation_of_winner_eq {r : ℝ} {b : Fin n → ℝ} (hb : b (vickreyWinner b) = r) :
    SingleItemPricing.reserveAllocation r b = Pi.single (vickreyWinner b) 1 := by
  unfold SingleItemPricing.reserveAllocation
  exact ite_eq_left hb.ge

end Pointwise

/-! ### Boundary charges, measurability and bounds of the at-least-`r` auction

For a nonnegative reserve, the winner of the at-least-`r` auction pays `reservePrice r b i`, the
larger of `r` and every other bid (the price of `SingleItemReserveAuction`). -/

section Membership

variable {n : ℕ} [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
private theorem measurable_reservePrice (r : ℝ) (i : Fin n) :
    Measurable fun b : Fin n → ℝ => reservePrice r b i := by
  unfold reservePrice
  generalize Finset.univ.erase i = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact measurable_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (measurable_pi_apply a).max ih

private theorem reserveAllocation_apply (r : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    SingleItemPricing.reserveAllocation r b i =
      if r ≤ b i ∧ vickreyWinner b = i then 1 else 0 := by
  unfold SingleItemPricing.reserveAllocation
  by_cases hw : vickreyWinner b = i
  · subst hw
    by_cases hr : r ≤ b (vickreyWinner b) <;> simp [hr]
  · have hn : ¬(r ≤ b i ∧ vickreyWinner b = i) := fun h => hw h.2
    rw [ite_eq_right hn]
    split_ifs <;> simp [Ne.symm hw]

private theorem reservePayment_apply {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    SingleItemPricing.reservePayment r b i =
      if r ≤ b i ∧ vickreyWinner b = i then reservePrice r b i else 0 := by
  unfold SingleItemPricing.reservePayment
  by_cases hw : vickreyWinner b = i
  · subst hw
    by_cases hr' : r ≤ b (vickreyWinner b) <;> simp [hr', reservePrice_vickreyWinner hr]
  · have hn : ¬(r ≤ b i ∧ vickreyWinner b = i) := fun h => hw h.2
    rw [ite_eq_right hn]
    split_ifs <;> simp [Ne.symm hw]

private theorem measurableSet_reserveWins (r : ℝ) (i : Fin n) :
    MeasurableSet {b : Fin n → ℝ | r ≤ b i ∧ vickreyWinner b = i} :=
  (measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_vickreyWinner_eq i)

private theorem measurable_reserveAllocation (r : ℝ) (i : Fin n) :
    Measurable fun b => SingleItemPricing.reserveAllocation r b i := by
  simp_rw [reserveAllocation_apply]
  exact Measurable.ite (measurableSet_reserveWins r i) measurable_const measurable_const

private theorem measurable_reservePayment {r : ℝ} (hr : 0 ≤ r) (i : Fin n) :
    Measurable fun b => SingleItemPricing.reservePayment r b i := by
  simp_rw [reservePayment_apply hr]
  exact Measurable.ite (measurableSet_reserveWins r i) (measurable_reservePrice r i)
    measurable_const

private theorem abs_reserveAllocation_le (r : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    |SingleItemPricing.reserveAllocation r b i| ≤ 1 := by
  rw [reserveAllocation_apply]
  split_ifs <;> simp

private theorem abs_reservePayment_le {r : ℝ} (hr : 0 ≤ r) {b : Fin n → ℝ} {i : Fin n} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ j, j ≠ i → b j ≤ C) :
    |SingleItemPricing.reservePayment r b i| ≤ r + C := by
  rw [reservePayment_apply hr]
  have h1 : r ≤ reservePrice r b i := (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have h2 : reservePrice r b i ≤ r + C := (Finset.fold_max_le _).2
    ⟨by linarith, fun j hj => (hC j (Finset.ne_of_mem_erase hj)).trans (by linarith)⟩
  split_ifs
  · rw [abs_of_nonneg (hr.trans h1)]
    exact h2
  · rw [abs_zero]
    linarith

/-- **On the boundary (weak reserve).** For a nonnegative reserve, when the highest bid equals
`r`, the winner of `SingleItemPricing.reservePayment` is charged `r`. -/
theorem reservePayment_of_winner_eq {r : ℝ} (hr : 0 ≤ r) {b : Fin n → ℝ}
    (hb : b (vickreyWinner b) = r) :
    SingleItemPricing.reservePayment r b = Pi.single (vickreyWinner b) r := by
  unfold SingleItemPricing.reservePayment
  rw [ite_eq_left hb.ge, ← reservePrice_vickreyWinner hr]
  congr 1
  exact le_antisymm
    ((Finset.fold_max_le _).2 ⟨le_rfl, fun j _ => (vickreyWinner_max b j).trans hb.le⟩)
    ((Finset.le_fold_max _).2 (Or.inl le_rfl))

/-- **On the boundary (strict reserve).** For a nonnegative reserve and nonnegative bids, when
the highest bid equals `r`, nobody pays in `reservePay`. With `reservePayment_of_winner_eq`, the
two winner charges are `r` and `0`; they differ exactly when `r > 0`. -/
theorem reservePay_of_winner_eq {r : ℝ} (hr : 0 ≤ r) {b : Fin n → ℝ} (hb0 : ∀ j, 0 ≤ b j)
    (hb : b (vickreyWinner b) = r) : reservePay r b = 0 := by
  funext i
  rw [reservePay_eq_reservePrice_mul hr b i (hb0 i), reserveAlloc_of_winner_eq hb, Pi.zero_apply,
    mul_zero]

end Membership

section LawMembership

variable {n : ℕ} [Nonempty (Fin n)] {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}

/- The common-reserve lazy auction is ex-post individually rational for a nonnegative reserve:
it is the eager auction with the same reserve. -/
private theorem lazyReserve_const_isIndividuallyRational {r : ℝ} (hr : 0 ≤ r) :
    (PersonalizedReserve.lazyReserve n (fun _ => r)).IsIndividuallyRational := by
  have hIR := PersonalizedReserve.eagerReserve_isIndividuallyRational (n := n) (r := fun _ => r)
    (fun _ => hr)
  intro i v b hv hb
  have e : (PersonalizedReserve.lazyReserve n (fun _ => r)).utility i v (update b i v) =
      (PersonalizedReserve.eagerReserve n (fun _ => r)).utility i v (update b i v) := by
    unfold QuasilinearMechanism.utility
    rw [PersonalizedReserve.eagerReserve_const_alloc_eq_lazy hr,
      PersonalizedReserve.eagerReserve_const_pay_eq_lazy hr]
  rw [e]
  exact hIR i v b hv hb

/-- **The at-least-`r` auction is admissible.** For every nonnegative reserve `r`, under
independent values with continuous, strictly positive densities of mass one on `[0, h i]`,
`h i > 0`, possibly different for each bidder, the second-price auction that sells at a highest
bid of at least `r` belongs to `IsFeasibleBICIR`: measurable allocations feasible at every
profile, payments integrable jointly and at every legal fixed own report, Bayesian incentive
compatibility and interim individual rationality on `[0, h i]`. -/
theorem isFeasibleBICIR_reservePayment (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) {r : ℝ} (hr : 0 ≤ r) :
    IsFeasibleBICIR f h (SingleItemPricing.reserveAllocation r)
      (SingleItemPricing.reservePayment r) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  set μ := Measure.pi (valueLaw f (fun _ => 0) h)
  set C := ∑ j, h j
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => (hh j).le
  have hle : ∀ j, h j ≤ C := fun j =>
    Finset.single_le_sum (fun k _ => (hh k).le) (Finset.mem_univ j)
  have hbox : ∀ᵐ t ∂μ, ∀ j, t j ∈ Icc 0 (h j) := ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)
  have hnn : ∀ᵐ t ∂μ, ∀ j, 0 ≤ t j := by
    filter_upwards [hbox] with t ht j using (ht j).1
  have hA : ∀ i s, Integrable (fun t => SingleItemPricing.reserveAllocation r (update t i s) i) μ :=
    fun i s => Integrable.of_bound ((measurable_reserveAllocation r i).comp
      (measurable_update_left (X := fun _ : Fin n => ℝ) (a := i) (x := s))).aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_reserveAllocation_le r _ i)
  have hP : ∀ i s, Integrable (fun t => SingleItemPricing.reservePayment r (update t i s) i) μ := by
    intro i s
    refine Integrable.of_bound ((measurable_reservePayment hr i).comp
      (measurable_update_left (X := fun _ : Fin n => ℝ) (a := i) (x := s))).aestronglyMeasurable
      (r + C) ?_
    filter_upwards [hbox] with t ht
    rw [Real.norm_eq_abs]
    refine abs_reservePayment_le hr hC0 fun j hj => ?_
    rw [update_of_ne hj]
    exact (ht j).2.trans (hle j)
  refine ⟨measurable_reserveAllocation r, fun t => ⟨fun i => ?_, ?_⟩, fun i => ?_,
    fun i s _ => hP i s, fun i => ?_, fun i s hs => ?_⟩
  · rw [reserveAllocation_apply]
    split_ifs <;> norm_num
  · rw [SingleItemPricing.sum_reserveAllocation]
    split_ifs <;> norm_num
  · refine Integrable.of_bound (measurable_reservePayment hr i).aestronglyMeasurable (r + C) ?_
    filter_upwards [hbox] with t ht
    rw [Real.norm_eq_abs]
    exact abs_reservePayment_le hr hC0 fun j _ => (ht j).2.trans (hle j)
  · exact (PersonalizedReserve.lazyReserve n (fun _ => r)).isIncentiveCompatibleOn_interim_of_isDSIC
      (PersonalizedReserve.lazyReserve_const_isDSIC hr) μ hnn le_rfl i (fun s _ => hA i s)
      (fun s _ => hP i s)
  · exact (PersonalizedReserve.lazyReserve n
      (fun _ => r)).truthfulUtility_interim_nonneg_of_isIndividuallyRational
      (lazyReserve_const_isIndividuallyRational hr) μ hnn i hs.1 (hA i s) (hP i s)

end LawMembership

/-! ### Agreement almost surely and in expectation -/

section Law

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}

/- Under the product of value laws with continuous, strictly positive densities of mass one on
`[0, h i]`, almost surely no bid equals `r`. -/
private theorem ae_forall_ne (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (r : ℝ) :
    ∀ᵐ b ∂(Measure.pi (valueLaw f (fun _ => 0) h)), ∀ j, b j ≠ r := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  refine ae_all_iff.2 fun j => ?_
  have hnull : ∀ᵐ s ∂(valueLaw f (fun _ => 0) h j), s ≠ r := by
    refine ae_iff.2 ?_
    have hset : {s : ℝ | ¬s ≠ r} = {r} := by ext s; simp
    rw [hset]
    have h0 : (volume.restrict (Icc (0 : ℝ) (h j))) {r} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton r)]
      exact measure_mono_null inter_subset_left (measure_singleton r)
    exact withDensity_absolutelyContinuous _ _ h0
  have hmp := measurePreserving_eval (valueLaw f (fun _ => 0) h) j
  rw [← hmp.map_eq] at hnull
  exact (ae_map_iff hmp.measurable.aemeasurable (measurableSet_singleton r).compl).mp hnull

/-- **The boundary is null.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, almost surely the highest bid is not `r`, for
every real `r`. -/
theorem ae_winner_ne [Nonempty (Fin n)] (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (r : ℝ) :
    ∀ᵐ b ∂(Measure.pi (valueLaw f (fun _ => 0) h)), b (vickreyWinner b) ≠ r := by
  filter_upwards [ae_forall_ne hh hfc hfpos hf1 r] with b hb using hb _

/-- **Agreement almost surely.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, and for a nonnegative reserve, the two reserve
auctions have the same allocation and payments at almost every profile. -/
theorem ae_reservePay_eq_reservePayment [Nonempty (Fin n)] (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ b ∂(Measure.pi (valueLaw f (fun _ => 0) h)),
      reserveAlloc r b = SingleItemPricing.reserveAllocation r b ∧
        reservePay r b = SingleItemPricing.reservePayment r b := by
  filter_upwards [ae_winner_ne hh hfc hfpos hf1 r,
    ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)] with b hb hbox
  exact ⟨reserveAlloc_eq_reserveAllocation hb,
    reservePay_eq_reservePayment hr (fun j => (hbox j).1) hb⟩

/-- **Agreement in expectation.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, possibly different for each bidder, and for a
nonnegative reserve, the two reserve auctions raise the same expected revenue. -/
theorem integral_sum_reservePay_eq_reservePayment [Nonempty (Fin n)] (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) {r : ℝ} (hr : 0 ≤ r) :
    ∫ b, ∑ i, reservePay r b i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ b, ∑ i, SingleItemPricing.reservePayment r b i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_reservePay_eq_reservePayment hh hfc hfpos hf1 hr] with b hb
  rw [hb.2]

end Law

end MathlibExt.GameTheory.MechanismDesign.SingleItemReserveBridge
