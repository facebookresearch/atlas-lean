/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Monopoly reserves give half the optimal revenue

Hartline and Roughgarden (EC 2009, Theorem 3.7) show that in matroid environments with
independent regular values, VCG with individual monopoly reserves earns at least half the
optimal expected revenue. This file proves the single-item case, for the eager auction
`eagerReserve` of `PersonalizedReserve`, in the model of `SingleParameter.integral_sum_payment_eq`:
bidder `i`'s value has a continuous positive density `f i` on `[a i, b i]` with `0 ≤ a i < b i`,
independently across bidders.

* `monopolyReserve`: the infimum of the values in `[a, b]` with nonnegative virtual value.
  Under the stated density and support assumptions this infimum is attained. For a regular
  bidder (virtual value monotone on `[a, b]`) the virtual value is nonnegative exactly from this
  point on (`virtualValue_nonneg_of_monopolyReserve_le`,
  `monopolyReserve_le_of_virtualValue_nonneg`).
* `integral_revenue_le_two_mul_eagerReserve` gives the comparison under explicit reserve and
  virtual-value conditions. `integral_revenue_le_two_mul_monopolyReserve` discharges those
  conditions for the personalized monopoly reserves. The comparison is against any measurable,
  interim incentive-compatible mechanism with jointly integrable payments and integrable
  payments after fixing any own report in its support, interim individual rationality
  at the lowest types, and single-item allocation constraints almost everywhere.
* `integral_revenue_le_two_mul_anonymousReserve`: for identically distributed bidders the
  monopoly reserves coincide, and the bound holds for the anonymous reserve auction.

The proof follows Hartline and Roughgarden. Myerson's identity subtracts each mechanism's
lowest-type rents from its expected virtual surplus (`SingleParameter.integral_sum_payment_eq`).
Those rents are nonnegative for the comparison mechanism and zero in the eager auction,
whose reserves are at least `a i`. Pointwise, if some bidder `i` has a positive
virtual value, it clears its reserve, so the eager auction sells: either to `i`, contributing
`φᵢ(tᵢ)` to its virtual surplus, or to another bidder, whose price is then at least
`tᵢ ≥ φᵢ(tᵢ)`. Hence the optimal mechanism's virtual surplus is at most the eager auction's
virtual surplus plus its revenue.

## References

* J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", *EC 2009*, 225–234,
  §3.2, Theorem 3.7 (single-item specialization).
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, (4.12).
-/

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open MeasureTheory Set SingleParameter

/-! ### Measurability of the Vickrey and eager rules -/

section Measurability

variable {n : ℕ} [Nonempty (Fin n)]

theorem measurable_vickreyWinner : Measurable (vickreyWinner : (Fin n → ℝ) → Fin n) :=
  measurable_to_countable' fun i => by
    simpa [Set.preimage, eq_comm] using measurableSet_vickreyWinner_eq i

/-- The price a given winner `w` would pay: the highest other bid, or `0` if there is none. -/
private noncomputable def priceIfWinner (w : Fin n) (b : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ.erase w).Nonempty then (Finset.univ.erase w).sup' h (fun j => b j) else 0

omit [Nonempty (Fin n)] in
private theorem measurable_priceIfWinner (w : Fin n) : Measurable (priceIfWinner w) := by
  unfold priceIfWinner
  by_cases h : (Finset.univ.erase w).Nonempty
  · simp only [h, ↓reduceDIte]
    have := Finset.measurable_sup' h (f := fun j (b : Fin n → ℝ) => b j)
      (fun j _ => measurable_pi_apply j)
    convert this using 1
    funext b
    rw [Finset.sup'_apply]
  · simp only [h, ↓reduceDIte]
    exact measurable_const

private theorem vickreyPrice_eq_priceIfWinner (b : Fin n → ℝ) :
    vickreyPrice b = priceIfWinner (vickreyWinner b) b := by
  unfold vickreyPrice priceIfWinner
  by_cases h : (Finset.univ.erase (vickreyWinner b)).Nonempty
  · rw [dite_eq_left (h.image b), dite_eq_left h,
      Finset.max'_eq_sup', Finset.sup'_image]
    rfl
  · have h' : ¬ ((Finset.univ.erase (vickreyWinner b)).image b).Nonempty :=
      fun hh => h hh.of_image
    rw [dite_eq_right h, dite_eq_right h']

theorem measurable_vickreyPrice : Measurable (vickreyPrice : (Fin n → ℝ) → ℝ) := by
  have he : (vickreyPrice : (Fin n → ℝ) → ℝ) =
      fun b => ∑ w, if vickreyWinner b = w then priceIfWinner w b else 0 := by
    funext b
    rw [vickreyPrice_eq_priceIfWinner, Finset.sum_ite_eq]
    simp
  rw [he]
  refine Finset.measurable_sum _ fun w _ => ?_
  exact Measurable.ite (measurableSet_vickreyWinner_eq w) (measurable_priceIfWinner w)
    measurable_const

omit [Nonempty (Fin n)] in
theorem measurable_filteredBid (r : Fin n → ℝ) :
    Measurable fun b : Fin n → ℝ => filteredBid r b := by
  refine Measurable.of_eval fun j => ?_
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
    (measurable_pi_apply j) measurable_const

theorem measurable_eagerWinner (r : Fin n → ℝ) :
    Measurable fun b : Fin n → ℝ => eagerWinner r b :=
  measurable_vickreyWinner.comp (measurable_filteredBid r)

theorem measurable_eagerPrice (r : Fin n → ℝ) :
    Measurable fun b : Fin n → ℝ => eagerPrice r b :=
  ((measurable_of_countable r).comp (measurable_eagerWinner r)).max
    (measurable_vickreyPrice.comp (measurable_filteredBid r))

theorem measurableSet_wins (r : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {b : Fin n → ℝ | Wins r b i} := by
  have he : {b : Fin n → ℝ | Wins r b i} =
      (⋃ j, {b : Fin n → ℝ | r j ≤ b j}) ∩ (fun b => eagerWinner r b) ⁻¹' {i} := by
    ext b
    simp [Wins, HasSurvivor]
  rw [he]
  exact (MeasurableSet.iUnion fun j => measurableSet_le measurable_const
    (measurable_pi_apply j)).inter (measurable_eagerWinner r (measurableSet_singleton i))

theorem measurable_eagerReserve_alloc (r : Fin n → ℝ) (i : Fin n) :
    Measurable fun b => (eagerReserve n r).alloc b i := by
  simp only [eagerReserve_alloc]
  exact Measurable.ite (measurableSet_wins r i) measurable_const measurable_const

theorem measurable_eagerReserve_pay (r : Fin n → ℝ) (i : Fin n) :
    Measurable fun b => (eagerReserve n r).pay b i := by
  simp only [eagerReserve_pay]
  exact Measurable.ite (measurableSet_wins r i) (measurable_eagerPrice r) measurable_const

/-- With nonnegative reserves, bidder `i`'s payment is between `0` and `max (b i) 0`, including
when its bid is negative. -/
theorem eagerReserve_pay_mem {r : Fin n → ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    0 ≤ (eagerReserve n r).pay b i ∧ (eagerReserve n r).pay b i ≤ max (b i) 0 := by
  rw [eagerReserve_pay]
  split
  · next h =>
    have h1 := reserve_le_price h
    have h2 := price_le_bid hr h
    have h0 : 0 ≤ r i := hr i
    exact ⟨h0.trans h1, h2.trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, le_max_right _ _⟩

end Measurability

/-! ### The pointwise inequality -/

section Pointwise

variable {n : ℕ} [Nonempty (Fin n)]

/-- The eager auction's virtual surplus at a profile: the winner's virtual value if some bid
clears its reserve, else `0`. -/
theorem sum_mul_eagerReserve_alloc (r t : Fin n → ℝ) (g : Fin n → ℝ) :
    ∑ i, g i * (eagerReserve n r).alloc t i =
      if HasSurvivor r t then g (eagerWinner r t) else 0 := by
  simp only [eagerReserve_alloc, mul_ite, mul_one, mul_zero]
  split
  · next h =>
    rw [Finset.sum_eq_single (eagerWinner r t)]
    · rw [ite_eq_left ⟨h, rfl⟩]
    · intro i _ hi
      exact ite_eq_right (fun hw => hi hw.2.symm)
    · intro hw; exact absurd (Finset.mem_univ _) hw
  · next h =>
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hw => h hw.1)

/-- **Pointwise Hartline–Roughgarden inequality.** For nonnegative reserves, suppose each
bidder’s score is at most its bid, is nonnegative when the bid clears its reserve, and is
positive only when the bid clears it. The total score of any nonnegative fractional allocation of
at most one unit is at most the eager allocation’s score plus the eager payments at that profile.
-/
theorem sum_mul_le_eagerReserve {r : Fin n → ℝ} (hr : 0 ≤ r) (t g q : Fin n → ℝ)
    (hA : ∀ i, r i ≤ t i → 0 ≤ g i) (hB : ∀ i, 0 < g i → r i ≤ t i) (hle : ∀ i, g i ≤ t i)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1) :
    ∑ i, g i * q i ≤
      ∑ i, g i * (eagerReserve n r).alloc t i + ∑ i, (eagerReserve n r).pay t i := by
  rw [sum_mul_eagerReserve_alloc, revenue_eq]
  set R := (if HasSurvivor r t then g (eagerWinner r t) else 0) +
    (if HasSurvivor r t then eagerPrice r t else 0) with hR
  have hR0 : 0 ≤ R := by
    rw [hR]
    split
    · next h =>
      have hw := eagerWinner_survives hr h
      have h1 := hA _ hw
      have h2 := reserve_le_price (r := r) (b := t) (i := eagerWinner r t) ⟨h, rfl⟩
      have h3 : 0 ≤ r (eagerWinner r t) := hr _
      linarith
    · simp
  have hpos : ∀ i, 0 < g i → g i ≤ R := by
    intro i hi
    have hri := hB i hi
    have hs : HasSurvivor r t := ⟨i, hri⟩
    have hw := eagerWinner_survives hr hs
    have hgw := hA _ hw
    have hwin : Wins r t (eagerWinner r t) := ⟨hs, rfl⟩
    have hp0 : 0 ≤ eagerPrice r t := (hr (eagerWinner r t)).trans (reserve_le_price hwin)
    rw [hR, ite_eq_left hs, ite_eq_left hs]
    by_cases hiw : i = eagerWinner r t
    · rw [← hiw]; linarith
    · have := bid_le_price hwin hiw hri
      linarith [hle i]
  calc ∑ i, g i * q i ≤ ∑ i, q i * R := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : 0 < g i
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hpos i hi) (hq0 i)
        · push Not at hi
          have := mul_nonpos_of_nonpos_of_nonneg hi (hq0 i)
          have := mul_nonneg (hq0 i) hR0
          linarith
    _ = (∑ i, q i) * R := (Finset.sum_mul _ _ _).symm
    _ ≤ R := mul_le_of_le_one_left hR0 hq1

end Pointwise

/-! ### One bidder's value law -/

section Density

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The distribution function of a probability density on `[a, b]` is at most `1`. -/
theorem integral_density_le_one (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) {v : ℝ} (hv : v ∈ Icc a b) :
    ∫ s in a..v, f s ≤ 1 := by
  have hab : a ≤ b := hv.1.trans hv.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hii : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable f volume x y :=
    fun x y hx hy => (hfc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii a v ha hv) (hii v b hv hb)
  have hnn : 0 ≤ ∫ s in v..b, f s :=
    intervalIntegral.integral_nonneg hv.2 (fun x hx => (hfpos x ⟨hv.1.trans hx.1, hx.2⟩).le)
  linarith

/-- **The virtual value is at most the value** on the support. -/
theorem virtualValue_le_self (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) {v : ℝ} (hv : v ∈ Icc a b) :
    virtualValue f a b hf1 v ≤ v := by
  unfold virtualValue
  have := div_nonneg (sub_nonneg.2 (integral_density_le_one hfc hfpos hf1 hv)) (hfpos v hv).le
  linarith

/-- At the top of the support the virtual value is the value. -/
theorem virtualValue_right (hf1 : ∫ t in a..b, f t = 1) : virtualValue f a b hf1 b = b := by
  unfold virtualValue
  rw [hf1]
  simp

theorem continuousOn_virtualValue (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) :
    ContinuousOn (virtualValue f a b hf1) (Icc a b) := by
  have hInt : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]
    exact hfc.integrableOn_Icc
  have hF : ContinuousOn (fun s => ∫ u in a..s, f u) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f)
      (a := a) (b := b) hInt
    rw [uIcc_of_le hab.le] at h
    exact h
  have hnum : ContinuousOn (fun s => 1 - ∫ u in a..s, f u) (Icc a b) :=
    continuousOn_const.sub hF
  have hdiv : ContinuousOn ((fun s => 1 - ∫ u in a..s, f u) / f) (Icc a b) :=
    hnum.div hfc (fun s hs => ne_of_gt (hfpos s hs))
  exact continuousOn_id.sub hdiv

/-- The values of `[a, b]` with nonnegative virtual value. -/
noncomputable def nonnegVirtualSet (f : ℝ → ℝ) (a b : ℝ) (hf1 : ∫ t in a..b, f t = 1) :
    Set ℝ :=
  Icc a b ∩ virtualValue f a b hf1 ⁻¹' Ici 0

/-- **Monopoly reserve.** The infimum of the values in `[a, b]` at which the virtual value is
nonnegative, for a density normalized on the interval. -/
noncomputable def monopolyReserve (f : ℝ → ℝ) (a b : ℝ) (hf1 : ∫ t in a..b, f t = 1) : ℝ :=
  sInf (nonnegVirtualSet f a b hf1)

theorem monopolyReserve_mem (hab : a < b) (hb : 0 ≤ b) (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) :
    monopolyReserve f a b hf1 ∈ nonnegVirtualSet f a b hf1 := by
  have hclosed : IsClosed (nonnegVirtualSet f a b hf1) :=
    (continuousOn_virtualValue hab hfc hfpos hf1).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hne : (nonnegVirtualSet f a b hf1).Nonempty :=
    ⟨b, ⟨hab.le, le_rfl⟩, by
      change 0 ≤ virtualValue f a b hf1 b
      rw [virtualValue_right]; exact hb⟩
  exact hclosed.csInf_mem hne ⟨a, fun _ hx => hx.1.1⟩

/-- For a normalized density on `[a, b]`, a value in `[a, b]` with nonnegative virtual value is
at least the monopoly reserve. -/
theorem monopolyReserve_le_of_virtualValue_nonneg (hf1 : ∫ t in a..b, f t = 1) {v : ℝ}
    (hv : v ∈ Icc a b) (h : 0 ≤ virtualValue f a b hf1 v) : monopolyReserve f a b hf1 ≤ v :=
  csInf_le ⟨a, fun _ hx => hx.1.1⟩ ⟨hv, h⟩

/-- **Regularity.** For a continuous, positive, normalized density on `[a, b]` with `a < b`, `0 ≤
b`, and monotone virtual value, every value in `[a, b]` at or above the monopoly reserve has
nonnegative virtual value. -/
theorem virtualValue_nonneg_of_monopolyReserve_le (hab : a < b) (hb : 0 ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) (hreg : MonotoneOn (virtualValue f a b hf1) (Icc a b))
    {v : ℝ} (hv : v ∈ Icc a b) (h : monopolyReserve f a b hf1 ≤ v) :
    0 ≤ virtualValue f a b hf1 v := by
  have hm := monopolyReserve_mem hab hb hfc hfpos hf1
  exact hm.2.trans (hreg hm.1 hv h)

theorem le_monopolyReserve (hab : a < b) (hb : 0 ≤ b) (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) :
    a ≤ monopolyReserve f a b hf1 :=
  (monopolyReserve_mem hab hb hfc hfpos hf1).1.1

/-- For a continuous, normalized density `f` on `[a, b]`, at an interior price `x` with `f x ≠ 0`
the derivative of posted-price revenue is `-φ(x) f(x)`, where `φ` is the virtual value. -/
theorem hasDerivAt_postedRevenue (hfc : ContinuousOn f (Icc a b))
    (hf1 : ∫ t in a..b, f t = 1) {x : ℝ} (hx : x ∈ Ioo a b) (hfx : f x ≠ 0) :
    HasDerivAt (fun p => p * (1 - ∫ s in a..p, f s))
      (-(virtualValue f a b hf1 x * f x)) x := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hii : IntervalIntegrable f volume a x :=
    (hfc.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hcont : ContinuousAt f x := hfc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmeas : StronglyMeasurableAtFilter f (nhds x) volume :=
    (hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hF := intervalIntegral.integral_hasDerivAt_right hii hmeas hcont
  have h := (hasDerivAt_id' x).mul (hF.const_sub (1 : ℝ))
  rw [virtualValue_mul_density hf1 hfx]
  convert h using 1
  ring

/-- **Maximal posted-price revenue on the support.** For a continuous, positive, normalized
density on `[a, b]` with `a < b`, `0 ≤ b`, and monotone virtual value, the monopoly reserve
maximizes posted-price revenue over `[a, b]`. -/
theorem postedRevenue_le_monopolyReserve (hab : a < b) (hb : 0 ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) (hreg : MonotoneOn (virtualValue f a b hf1) (Icc a b))
    {p : ℝ} (hp : p ∈ Icc a b) :
    p * (1 - ∫ s in a..p, f s) ≤
      monopolyReserve f a b hf1 * (1 - ∫ s in a..monopolyReserve f a b hf1, f s) := by
  set ρ := monopolyReserve f a b hf1 with hρ
  have hm := monopolyReserve_mem hab hb hfc hfpos hf1
  have hρab : ρ ∈ Icc a b := hm.1
  set R : ℝ → ℝ := fun p => p * (1 - ∫ s in a..p, f s) with hR
  have hInt : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]; exact hfc.integrableOn_Icc
  have hFc : ContinuousOn (fun s => ∫ u in a..s, f u) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f)
      (a := a) (b := b) hInt
    rwa [uIcc_of_le hab.le] at h
  have hRc : ContinuousOn R (Icc a b) := continuousOn_id.mul (continuousOn_const.sub hFc)
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt R (-(virtualValue f a b hf1 x * f x)) x :=
    fun x hx => hasDerivAt_postedRevenue hfc hf1 hx (hfpos x (Ioo_subset_Icc_self hx)).ne'
  have hup : MonotoneOn R (Icc a ρ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -(virtualValue f a b hf1 x * f x))
      (convex_Icc a ρ)
      (hRc.mono (Icc_subset_Icc le_rfl hρab.2)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hderiv x ⟨hx.1, hx.2.trans_le hρab.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxab : x ∈ Icc a b := ⟨hx.1.le, (hx.2.trans_le hρab.2).le⟩
      have hneg : virtualValue f a b hf1 x < 0 := by
        by_contra hc
        push Not at hc
        exact absurd (monopolyReserve_le_of_virtualValue_nonneg hf1 hxab hc) (not_le.2 hx.2)
      have := mul_neg_of_neg_of_pos hneg (hfpos x hxab)
      linarith
  have hdown : AntitoneOn R (Icc ρ b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -(virtualValue f a b hf1 x * f x))
      (convex_Icc ρ b)
      (hRc.mono (Icc_subset_Icc hρab.1 le_rfl)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hderiv x ⟨hρab.1.trans_lt hx.1, hx.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxab : x ∈ Icc a b := ⟨hρab.1.trans hx.1.le, hx.2.le⟩
      have hnn := virtualValue_nonneg_of_monopolyReserve_le hab hb hfc hfpos hf1 hreg hxab
        hx.1.le
      have := mul_nonneg hnn (hfpos x hxab).le
      linarith
  change R p ≤ R ρ
  rcases le_total p ρ with h | h
  · exact hup ⟨hp.1, h⟩ ⟨hρab.1, le_rfl⟩ h
  · exact hdown ⟨le_rfl, hρab.2⟩ ⟨h, hp.2⟩ h

end Density

/-! ### Expected revenue -/

section Bound

variable {n : ℕ} [Nonempty (Fin n)] {f : Fin n → ℝ → ℝ} {a b : Fin n → ℝ}

omit [Nonempty (Fin n)] in
/-- Under the product of the value laws, almost every profile lies in the box of supports. -/
theorem ae_forall_mem_Icc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1) :
    ∀ᵐ t ∂(Measure.pi (valueLaw f a b)), ∀ i, t i ∈ Icc (a i) (b i) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  rw [ae_all_iff]
  intro i
  have hν : ∀ᵐ s ∂(valueLaw f a b i), s ∈ Icc (a i) (b i) := by
    apply ae_iff.mpr
    change (valueLaw f a b i) (Icc (a i) (b i))ᶜ = 0
    have h0 : (volume.restrict (Icc (a i) (b i))) (Icc (a i) (b i))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    exact withDensity_absolutelyContinuous (volume.restrict (Icc (a i) (b i)))
      (fun t => ENNReal.ofReal (f i t)) h0
  have hmp := measurePreserving_eval (valueLaw f a b) i
  rw [← hmp.map_eq] at hν
  exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Icc).mp hν

omit [Nonempty (Fin n)] in
/-- A virtual value times a measurable rule bounded by `1` is integrable. -/
theorem integrable_virtualValue_mul (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (i : Fin n) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (hg1 : ∀ t, |g t| ≤ 1) :
    Integrable (fun t => virtualValue (f i) (a i) (b i) (hf1 i) (t i) * g t)
      (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  have hφc := continuousOn_virtualValue (hab i) (hfc i) (hfpos i) (hf1 i)
  obtain ⟨x, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hab i).le) hφc.norm
  set C := ‖virtualValue (f i) (a i) (b i) (hf1 i) x‖
  have hφae : AEStronglyMeasurable (fun t => virtualValue (f i) (a i) (b i) (hf1 i) t)
      (valueLaw f a b i) :=
    AEStronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous (volume.restrict (Icc (a i) (b i)))
        (fun t => ENNReal.ofReal (f i t)))
      ((hφc.aemeasurable measurableSet_Icc).aestronglyMeasurable)
  have hφeval : AEStronglyMeasurable (fun t => virtualValue (f i) (a i) (b i) (hf1 i) (t i))
      (Measure.pi (valueLaw f a b)) :=
    hφae.comp_measurePreserving (measurePreserving_eval (valueLaw f a b) i)
  have hgint : Integrable g (Measure.pi (valueLaw f a b)) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hg1 t)
  refine Integrable.bdd_mul hgint hφeval (c := C) ?_
  filter_upwards [ae_forall_mem_Icc hab hfc hfpos hf1] with t ht
  exact hxmax (ht i)

/-! ### The eager auction as a Bayesian mechanism -/

section EagerBayes

variable {r : Fin n → ℝ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem eagerReserve_alloc_mem_Icc (t : Fin n → ℝ) (i : Fin n) :
    (eagerReserve n r).alloc t i ∈ Icc (0 : ℝ) 1 := by
  rw [eagerReserve_alloc]
  split <;> norm_num

omit [IsFiniteMeasure μ] in
theorem sum_eagerReserve_alloc_le_one (t : Fin n → ℝ) :
    ∑ i, (eagerReserve n r).alloc t i ≤ 1 := by
  have := sum_mul_eagerReserve_alloc r t (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  split <;> norm_num

theorem integrable_eagerReserve_alloc_update (i : Fin n) (z : ℝ) :
    Integrable (fun t => (eagerReserve n r).alloc (Function.update t i z) i) μ := by
  refine Integrable.of_bound ((measurable_eagerReserve_alloc r i).comp
    measurable_update_left).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  have := eagerReserve_alloc_mem_Icc (r := r) (Function.update t i z) i
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem integrable_eagerReserve_pay_update (hr : 0 ≤ r) (i : Fin n) (z : ℝ) :
    Integrable (fun t => (eagerReserve n r).pay (Function.update t i z) i) μ := by
  refine Integrable.of_bound ((measurable_eagerReserve_pay r i).comp
    measurable_update_left).aestronglyMeasurable (max z 0) (ae_of_all _ fun t => ?_)
  obtain ⟨h0, h1⟩ := eagerReserve_pay_mem hr (Function.update t i z) i
  rw [Function.update_self] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Interim utility of bidder `i` reporting `z` with value `v` is the expected ex-post utility. -/
theorem eagerReserve_interim_utility (hr : 0 ≤ r) (i : Fin n) (v z : ℝ) :
    v * interimAlloc μ (eagerReserve n r).alloc i z - interimPayment μ (eagerReserve n r).pay i z
      = ∫ t, (eagerReserve n r).utility i v (Function.update t i z) ∂μ := by
  unfold interimAlloc interimPayment QuasilinearMechanism.utility
  rw [← integral_const_mul, ← integral_sub
    ((integrable_eagerReserve_alloc_update μ i z).const_mul v)
    (integrable_eagerReserve_pay_update μ hr i z)]

/-- **Dominant-strategy truthfulness integrates to Bayesian truthfulness.** With nonnegative
reserves, the eager auction is interim incentive-compatible on every interval of values under any
finite measure on bid profiles. -/
theorem eagerReserve_isIncentiveCompatibleOn (hr : 0 ≤ r) (i : Fin n) (lo hi : ℝ) :
    IsIncentiveCompatibleOn (interimAlloc μ (eagerReserve n r).alloc i)
      (interimPayment μ (eagerReserve n r).pay i) lo hi := by
  intro s _ v _
  unfold truthfulUtility
  rw [eagerReserve_interim_utility μ hr, eagerReserve_interim_utility μ hr]
  refine integral_mono ?_ ?_ fun t => utility_update_le hr i v s t
  · exact ((integrable_eagerReserve_alloc_update μ i s).const_mul v).sub
      (integrable_eagerReserve_pay_update μ hr i s)
  · exact ((integrable_eagerReserve_alloc_update μ i v).const_mul v).sub
      (integrable_eagerReserve_pay_update μ hr i v)

/-- **Interim individual rationality.** With nonnegative reserves, truthful interim utility in
the eager auction is nonnegative at every value under any finite measure on bid profiles. -/
theorem eagerReserve_truthfulUtility_nonneg (hr : 0 ≤ r) (i : Fin n) (v : ℝ) :
    0 ≤ truthfulUtility (interimAlloc μ (eagerReserve n r).alloc i)
      (interimPayment μ (eagerReserve n r).pay i) v := by
  unfold truthfulUtility
  rw [eagerReserve_interim_utility μ hr]
  exact integral_nonneg fun t => utility_update_self_nonneg hr i v t

/-- **Upper bound on utility at or below the reserve.** With nonnegative reserves, a bidder whose
value is at or below its own reserve has truthful interim utility at most zero under any finite
measure on bid profiles. -/
theorem eagerReserve_truthfulUtility_nonpos (hr : 0 ≤ r) (i : Fin n) {v : ℝ} (hv : v ≤ r i) :
    truthfulUtility (interimAlloc μ (eagerReserve n r).alloc i)
      (interimPayment μ (eagerReserve n r).pay i) v ≤ 0 := by
  unfold truthfulUtility
  rw [eagerReserve_interim_utility μ hr]
  refine integral_nonpos fun t => ?_
  change (eagerReserve n r).utility i v (Function.update t i v) ≤ 0
  rw [eagerReserve_utility]
  split
  · next h => linarith [reserve_le_price h]
  · exact le_rfl

end EagerBayes

/-- Under the product of the value laws, the eager auction's payments are integrable. -/
theorem integrable_eagerReserve_pay (hab : ∀ i, a i < b i)
    (ha0 : ∀ i, 0 ≤ a i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {r : Fin n → ℝ} (hr : 0 ≤ r) (i : Fin n) :
    Integrable (fun t => (eagerReserve n r).pay t i) (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  refine Integrable.of_bound (measurable_eagerReserve_pay r i).aestronglyMeasurable (b i) ?_
  filter_upwards [ae_forall_mem_Icc hab hfc hfpos hf1] with t ht
  obtain ⟨h0, h1⟩ := eagerReserve_pay_mem hr t i
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1.trans (max_le (ht i).2 ((ha0 i).trans (hab i).le))

/-- **Hartline–Roughgarden, single item (Theorem 3.7, general reserve form).** Consider one item
and independent buyers with continuous, positive, normalized densities on `[a i, b i]`, where `0
≤ a i < b i`. Each reserve is at least its buyer’s lowest type. On the support, the virtual value
is nonnegative at or above the reserve and is positive only at or above it. Allocations are
measurable, lie in `[0, 1]`, and sum to at most one almost surely. Each payment is integrable
under the product law, both jointly and after fixing any own report in its support. The
comparator is interim incentive-compatible on each support and interim individually rational at
each lowest type. Expected comparator revenue is at most twice expected eager revenue with those
reserves. -/
theorem integral_revenue_le_two_mul_eagerReserve (hab : ∀ i, a i < b i) (ha0 : ∀ i, 0 ≤ a i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {r : Fin n → ℝ} (hra : ∀ i, a i ≤ r i)
    (hA : ∀ i, ∀ v ∈ Icc (a i) (b i), r i ≤ v → 0 ≤ virtualValue (f i) (a i) (b i) (hf1 i) v)
    (hB : ∀ i, ∀ v ∈ Icc (a i) (b i), 0 < virtualValue (f i) (a i) (b i) (hf1 i) v → r i ≤ v)
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ᵐ t ∂(Measure.pi (valueLaw f a b)), ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hxs : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      2 * ∫ t, ∑ i, (eagerReserve n r).pay t i ∂(Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  set μ := Measure.pi (valueLaw f a b) with hμ
  have hr0 : 0 ≤ r := fun i => (ha0 i).trans (hra i)
  set V := eagerReserve n r with hV
  have hb0 : ∀ i, 0 ≤ b i := fun i => (ha0 i).trans (hab i).le
  have hbox := ae_forall_mem_Icc hab hfc hfpos hf1
  -- the eager auction's rules
  have hVp : ∀ t i, V.alloc t i ∈ Icc (0 : ℝ) 1 := eagerReserve_alloc_mem_Icc
  have hVabs : ∀ t i, |V.alloc t i| ≤ 1 := fun t i => by
    have := hVp t i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hVpm : ∀ i, Measurable fun t => V.alloc t i := measurable_eagerReserve_alloc r
  have hVx : ∀ i, Integrable (fun t => V.pay t i) μ :=
    integrable_eagerReserve_pay hab ha0 hfc hfpos hf1 hr0
  have hVxs : ∀ i z, Integrable (fun t => V.pay (Function.update t i z) i) μ :=
    integrable_eagerReserve_pay_update μ hr0
  have hVIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc μ V.alloc i)
      (interimPayment μ V.pay i) (a i) (b i) :=
    fun i => eagerReserve_isIncentiveCompatibleOn μ hr0 i (a i) (b i)
  have hVU : ∀ i, truthfulUtility (interimAlloc μ V.alloc i) (interimPayment μ V.pay i) (a i)
      ≤ 0 := fun i => eagerReserve_truthfulUtility_nonpos μ hr0 i (hra i)
  -- the two revenue identities
  have hVid := integral_sum_payment_eq f a b hab hfc hfpos hf1 hVpm hVp hVx
    (fun i s _ => hVxs i s) hVIC
  have hMid := integral_sum_payment_eq f a b hab hfc hfpos hf1 hpm hp hx hxs hIC
  rw [← hμ] at hVid hMid
  -- integrability of the virtual surpluses
  have habs : ∀ t i, |p t i| ≤ 1 := fun t i => by
    have := hp t i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hMint : Integrable (fun t => ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * p t i)
      μ := integrable_finsetSum _ fun i _ =>
    integrable_virtualValue_mul hab hfc hfpos hf1 i (hpm i) (fun t => habs t i)
  have hVint : Integrable
      (fun t => ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * V.alloc t i) μ :=
    integrable_finsetSum _ fun i _ =>
      integrable_virtualValue_mul hab hfc hfpos hf1 i (hVpm i) (fun t => hVabs t i)
  have hRint : Integrable (fun t => ∑ i, V.pay t i) μ :=
    integrable_finsetSum _ fun i _ => hVx i
  -- the pointwise inequality, almost everywhere
  have hpt : (fun t => ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * p t i) ≤ᵐ[μ]
      fun t => (∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * V.alloc t i) +
        ∑ i, V.pay t i := by
    filter_upwards [hbox, hfeas] with t ht hft
    exact sum_mul_le_eagerReserve hr0 t (fun i => virtualValue (f i) (a i) (b i) (hf1 i) (t i))
      (fun i => p t i) (fun i h => hA i (t i) (ht i) h) (fun i h => hB i (t i) (ht i) h)
      (fun i => virtualValue_le_self (hfc i) (hfpos i) (hf1 i) (ht i)) (fun i => (hp t i).1) hft
  have hmono : ∫ t, ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * p t i ∂μ ≤
      ∫ t, ((∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) * V.alloc t i) +
        ∑ i, V.pay t i) ∂μ := integral_mono_ae hMint (hVint.add hRint) hpt
  rw [integral_add hVint hRint] at hmono
  have hUM : 0 ≤ ∑ i, truthfulUtility (interimAlloc μ p i) (interimPayment μ x i) (a i) :=
    Finset.sum_nonneg fun i _ => hIR i
  have hUV : ∑ i, truthfulUtility (interimAlloc μ V.alloc i) (interimPayment μ V.pay i) (a i)
      ≤ 0 := Finset.sum_nonpos fun i _ => hVU i
  linarith

/-- **Hartline–Roughgarden, single item (Theorem 3.7).** For one item, buyers have independent,
continuous, positive, normalized densities on compact nonnegative intervals of positive length
and monotone virtual values. Allocations are measurable, lie in `[0, 1]`, and sum to at most one
almost surely. Each payment is integrable under the product law, both jointly and after fixing
any own report in its support. The comparator is interim incentive-compatible on each support and
interim individually rational at each lowest type. Expected comparator revenue is at most twice
the expected revenue of the eager auction with personalized monopoly reserves (Hartline and
Roughgarden, Theorem 3.7). -/
theorem integral_revenue_le_two_mul_monopolyReserve (hab : ∀ i, a i < b i)
    (ha0 : ∀ i, 0 ≤ a i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i)))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ᵐ t ∂(Measure.pi (valueLaw f a b)), ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hxs : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      2 * ∫ t, ∑ i, (eagerReserve n
        (fun i => monopolyReserve (f i) (a i) (b i) (hf1 i))).pay t i
          ∂(Measure.pi (valueLaw f a b)) := by
  have hb0 : ∀ i, 0 ≤ b i := fun i => (ha0 i).trans (hab i).le
  refine integral_revenue_le_two_mul_eagerReserve hab ha0 hfc hfpos hf1
    (fun i => le_monopolyReserve (hab i) (hb0 i) (hfc i) (hfpos i) (hf1 i))
    (fun i v hv h => virtualValue_nonneg_of_monopolyReserve_le (hab i) (hb0 i) (hfc i)
      (hfpos i) (hf1 i) (hreg i) hv h)
    (fun i v hv h => monopolyReserve_le_of_virtualValue_nonneg (hf1 i) hv h.le)
    hpm hp hfeas hx hxs hIC hIR

/-- **Identical regular bidders: the anonymous reserve.** For one item, buyers are independent
draws from the same continuous, positive, normalized density on a compact nonnegative interval of
positive length, with monotone virtual value. Allocations are measurable, lie in `[0, 1]`, and
sum to at most one almost surely. Each payment is integrable under the product law, both jointly
and after fixing any own report in its support. The comparator is interim incentive-compatible on
each support and interim individually rational at each lowest type. Expected comparator revenue
is at most twice the expected revenue of the second-price auction with the common monopoly
reserve. -/
theorem integral_revenue_le_two_mul_anonymousReserve {f₀ : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab : a₀ < b₀) (ha0 : 0 ≤ a₀) (hfc : ContinuousOn f₀ (Icc a₀ b₀))
    (hfpos : ∀ t ∈ Icc a₀ b₀, 0 < f₀ t) (hf1 : ∫ t in a₀..b₀, f₀ t = 1)
    (hreg : MonotoneOn (virtualValue f₀ a₀ b₀ hf1) (Icc a₀ b₀))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ᵐ t ∂(Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))),
      ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i)
      (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))))
    (hxs : ∀ i, ∀ s ∈ Icc a₀ b₀, Integrable (fun t => x (Function.update t i s) i)
      (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))))
    (hIC : ∀ i, IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) p i)
      (interimPayment (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) x i)
      a₀ b₀)
    (hIR : ∀ i, 0 ≤ truthfulUtility
      (interimAlloc (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) p i)
      (interimPayment (Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) x i)
      a₀) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) ≤
      2 * ∫ t, ∑ i, (anonymousReserve n (monopolyReserve f₀ a₀ b₀ hf1)).pay t i
          ∂(Measure.pi (valueLaw (fun _ => f₀) (fun _ => a₀) (fun _ => b₀))) :=
  integral_revenue_le_two_mul_monopolyReserve (f := fun _ => f₀) (a := fun _ => a₀)
    (b := fun _ => b₀) (fun _ => hab) (fun _ => ha0) (fun _ => hfc) (fun _ => hfpos)
    (fun _ => hf1) (fun _ => hreg) hpm hp hfeas hx hxs hIC hIR

/-- **Monopoly reserves versus any other personalized reserves.** For independent buyers with
continuous, positive, normalized densities on compact nonnegative intervals of positive length
and monotone virtual values, the eager auction with any nonnegative reserves earns in expectation
at most twice the eager auction with personalized monopoly reserves. -/
theorem integral_eagerReserve_le_two_mul_monopolyReserve (hab : ∀ i, a i < b i)
    (ha0 : ∀ i, 0 ≤ a i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i)))
    {r' : Fin n → ℝ} (hr' : 0 ≤ r') :
    ∫ t, ∑ i, (eagerReserve n r').pay t i ∂(Measure.pi (valueLaw f a b)) ≤
      2 * ∫ t, ∑ i, (eagerReserve n
        (fun i => monopolyReserve (f i) (a i) (b i) (hf1 i))).pay t i
          ∂(Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  exact integral_revenue_le_two_mul_monopolyReserve hab ha0 hfc hfpos hf1 hreg
    (measurable_eagerReserve_alloc r') eagerReserve_alloc_mem_Icc
    (ae_of_all _ sum_eagerReserve_alloc_le_one)
    (integrable_eagerReserve_pay hab ha0 hfc hfpos hf1 hr')
    (fun i s _ => integrable_eagerReserve_pay_update _ hr' i s)
    (fun i => eagerReserve_isIncentiveCompatibleOn _ hr' i (a i) (b i))
    (fun i => eagerReserve_truthfulUtility_nonneg _ hr' i (a i))

end Bound

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
