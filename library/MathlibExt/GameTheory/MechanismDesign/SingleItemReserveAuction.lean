/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # The second-price auction with a reserve: optimality for identically distributed values

The bidders' values are independent and identically distributed, with a continuous, strictly
positive density `g` of mass one on `[0, H]`, `H > 0`, and the seller's value is `0`; `φ` denotes
the virtual value of `g`. The second-price auction with
reserve `r` (`reserveAlloc`, `reservePay`) is the score auction
`SingleItemOptimalAuction.scoreAlloc` for the scores `z - r`: the highest report strictly
above `r` wins, the least index among equal highest reports, and the winner pays the maximum
of `r` and all other reports (so a lone winner pays `r`) when `r` and its own report are
nonnegative (`reservePay_eq_reservePrice_mul`). A report equal to `r` does not sell; in contrast,
`SingleItemPricing.reserveAllocation` (`UniformTwoReserve`) also sells when the highest report
equals `r`. For every reserve the mechanism is DSIC, ex-post individually rational and normalized
on nonnegative reports.

* **Weak regularity** (`integral_sum_pay_le_reserve`). If `φ` is nondecreasing on `[0, H]`,
  nonpositive on `[0, r]` and nonnegative on `(r, H]` (such an `r` exists, `exists_reserve`), the
  reserve auction maximizes virtual surplus at every profile of the support, so no mechanism in
  the benchmark class `IsFeasibleBICIR` (measurable allocations feasible at every profile,
  Bayesian incentive compatibility, interim individual rationality, and payments integrable
  jointly and at every legal fixed own report)
  earns more expected revenue. It raises the same revenue as the
  virtual-score auction `optimalAlloc` (`integral_sum_reservePay_eq_optimal`), but the two
  allocations can differ where the virtual value is flat: the reserve auction breaks a tie of
  virtual scores by the raw reports, the virtual-score auction by the least index.
* **Strict regularity** (`optimalAlloc_eq_reserveAlloc`, `optimalPay_eq_reservePay`). If `φ` is
  strictly increasing on `[0, H]` and `r ∈ [0, H]` is its zero (a zero exists,
  `exists_virtualValue_eq_zero`), the virtual-score auction is the reserve auction at every
  profile of the support, allocation and payment, with the least-index tie policy.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73, §5.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 5, §3.
* J. D. Hartline, *Mechanism Design and Approximation*, ch. 3.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

section Reserve

variable {n : ℕ}

/-- Score functions of the reserve auction: report minus reserve. -/
def reserveScore (r : ℝ) : Fin n → ℝ → ℝ := fun _ z => z - r

/-- **Allocation of the reserve auction**: the highest report strictly above `r`, least index
among equal highest reports; no sale if no report exceeds `r`. -/
noncomputable def reserveAlloc (r : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  scoreAlloc (reserveScore r) t i

/-- **Payment of the reserve auction** (Myerson's payment of its allocation). -/
noncomputable def reservePay (r : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  scorePay (reserveScore r) t i

/-- **Reserve price** faced by bidder `i`: the maximum of `r` and all other reports (`r` when
there is no other bidder). -/
noncomputable def reservePrice (r : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Finset.univ.erase i).fold max r t

/-- **The reserve auction** as a single-item quasilinear mechanism. -/
noncomputable def reserveMechanism (r : ℝ) : QuasilinearMechanism (Fin n) (feasibleSet (Fin n)) :=
  scoreMechanism (reserveScore r)

/-- The reserve score `z ↦ z - r` is measurable. -/
theorem measurable_reserveScore (r : ℝ) (j : Fin n) : Measurable (reserveScore r j) :=
  measurable_id.sub_const r

/-- The reserve score `z ↦ z - r` is monotone. -/
theorem monotone_reserveScore (r : ℝ) (j : Fin n) : Monotone (reserveScore r j) :=
  fun _ _ hab => sub_le_sub_right hab r

/-- For every reserve the auction is dominant-strategy incentive compatible on nonnegative
values and bids (`QuasilinearMechanism.IsDSIC`). -/
theorem reserveMechanism_isDSIC (r : ℝ) : (reserveMechanism (n := n) r).IsDSIC :=
  scoreMechanism_isDSIC (monotone_reserveScore r)

/-- For every reserve the auction is ex-post individually rational on nonnegative values and
bids. -/
theorem reserveMechanism_isIndividuallyRational (r : ℝ) :
    (reserveMechanism (n := n) r).IsIndividuallyRational :=
  scoreMechanism_isIndividuallyRational

/-- For every reserve the auction is normalized: a bid of `0` pays `0` against nonnegative
other bids. -/
theorem reserveMechanism_isNormalized (r : ℝ) : (reserveMechanism (n := n) r).IsNormalized :=
  scoreMechanism_isNormalized

/-- Bidder `i` wins with any own report strictly above its reserve price `reservePrice r t i`. -/
theorem reserveAlloc_update_of_lt {r : ℝ} {t : Fin n → ℝ} {i : Fin n} {z : ℝ}
    (hz : reservePrice r t i < z) : reserveAlloc r (update t i z) i = 1 := by
  have hc := (Finset.fold_max_lt _).1 hz
  apply scoreWinAlloc_of_isScoreWinner
  change IsScoreWinner (fun j => update t i z j - r) i
  refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
  · simp only [update_self]; linarith [hc.1]
  · simp only [update_self]
    by_cases hji : j = i
    · rw [hji, update_self]
    · rw [update_of_ne hji]
      linarith [hc.2 j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
  · simp only [update_self]
    have hji : j ≠ i := ne_of_lt hj
    rw [update_of_ne hji]
    linarith [hc.2 j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]

/-- Bidder `i` does not win with an own report strictly below `reservePrice r t i`. -/
theorem reserveAlloc_update_of_gt {r : ℝ} {t : Fin n → ℝ} {i : Fin n} {z : ℝ}
    (hz : z < reservePrice r t i) : reserveAlloc r (update t i z) i = 0 := by
  apply scoreWinAlloc_of_not_isScoreWinner
  change ¬ IsScoreWinner (fun j => update t i z j - r) i
  rintro ⟨h1, h2, -⟩
  simp only [update_self] at h1 h2
  rcases (Finset.lt_fold_max _).1 hz with hzr | ⟨j, hj, hzj⟩
  · linarith
  · have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have := h2 j
    rw [update_of_ne hji] at this
    linarith

/-- **Integral of a monotone step.** If `x` is monotone, `0` on `[0, c)` and `1` on `(c, v]`,
with `0 ≤ c` and `0 ≤ v`, then `∫₀^v x = max (v - c) 0`. -/
theorem integral_step_eq {x : ℝ → ℝ} (hx : Monotone x) {c v : ℝ} (hv : 0 ≤ v)
    (h0 : ∀ z, 0 ≤ z → z < c → x z = 0) (h1 : ∀ z, c < z → z ≤ v → x z = 1) (hc : 0 ≤ c) :
    ∫ z in (0 : ℝ)..v, x z = max (v - c) 0 := by
  rcases le_or_gt v c with hvc | hvc
  · rw [max_eq_right (by linarith)]
    have e : ∫ z in (0 : ℝ)..v, x z = ∫ z in (0 : ℝ)..v, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume c] with z hzc hz
      rw [uIoc_of_le hv] at hz
      exact h0 z hz.1.le (lt_of_le_of_ne (hz.2.trans hvc) hzc)
    rw [e, intervalIntegral.integral_zero]
  · rw [max_eq_left (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (b := c) hx.intervalIntegrable
        hx.intervalIntegrable]
    have e1 : ∫ z in (0 : ℝ)..c, x z = ∫ z in (0 : ℝ)..c, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume c] with z hzc hz
      rw [uIoc_of_le hc] at hz
      exact h0 z hz.1.le (lt_of_le_of_ne hz.2 hzc)
    have e2 : ∫ z in c..v, x z = ∫ z in c..v, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz => ?_)
      rw [uIoc_of_le hvc.le] at hz
      exact h1 z hz.1 hz.2
    rw [e1, e2, intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, zero_add]

/-- **Second-price-with-reserve payment.** For a nonnegative reserve and a nonnegative own
report, Myerson's payment of the reserve auction is `reservePrice r t i`, the maximum of `r`
and all other reports, for the winner and `0` otherwise. -/
theorem reservePay_eq_reservePrice_mul {r : ℝ} (hr : 0 ≤ r) (t : Fin n → ℝ) (i : Fin n)
    (hti : 0 ≤ t i) : reservePay r t i = reservePrice r t i * reserveAlloc r t i := by
  have hc0 : 0 ≤ reservePrice r t i := hr.trans ((Finset.le_fold_max _).2 (Or.inl le_rfl))
  have hmono : Monotone fun z => reserveAlloc r (update t i z) i :=
    monotone_scoreAlloc_update (monotone_reserveScore r) t i
  have hint := integral_step_eq hmono hti (fun z _ hz => reserveAlloc_update_of_gt hz)
    (fun z hz _ => reserveAlloc_update_of_lt hz) hc0
  have hpay : reservePay r t i = t i * reserveAlloc r (update t i (t i)) i -
      ∫ z in (0 : ℝ)..t i, reserveAlloc r (update t i z) i := rfl
  have hxt : reserveAlloc r (update t i (t i)) i = reserveAlloc r t i := by
    rw [update_eq_self]
  rw [hpay, hint, ← hxt]
  rcases lt_trichotomy (t i) (reservePrice r t i) with hlt | heq | hgt
  · rw [reserveAlloc_update_of_gt hlt, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), ← heq]; ring
  · rw [reserveAlloc_update_of_lt hgt, max_eq_left (by linarith)]; ring

variable {g : ℝ → ℝ} {H : ℝ} {hg1 : ∫ t in (0 : ℝ)..H, g t = 1}

/-- **Optimality of the reserve auction under weak regularity.** For independent, identically
distributed values with a continuous, strictly positive density `g` of mass one on `[0, H]`,
`H > 0`, whose virtual value is nondecreasing on `[0, H]`, nonpositive on `[0, r]` and
nonnegative on `(r, H]`, no mechanism in `IsFeasibleBICIR` (measurable allocations feasible at
every profile, Bayesian incentive compatibility, interim individual rationality, and payments
integrable jointly and at every legal fixed own report) earns more expected revenue than the
reserve auction. -/
theorem integral_sum_pay_le_reserve (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) {r : ℝ}
    (hneg : ∀ t ∈ Icc 0 H, t ≤ r → virtualValue g 0 H hg1 t ≤ 0)
    (hpos : ∀ t ∈ Icc 0 H, r < t → 0 ≤ virtualValue g 0 H hg1 t)
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hadm : IsFeasibleBICIR (fun _ => g) (fun _ => H) p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H))) ≤
      ∫ t, ∑ i, reservePay r t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H))) := by
  refine integral_sum_pay_le_scorePay (σ := reserveScore r)
    (measurable_reserveScore r) (monotone_reserveScore r) (fun _ => hH) (fun _ => hgc)
    (fun _ => hgpos) (fun _ => hg1) ?_ hadm
  filter_upwards [ae_all_iff.2 (ae_mem_Icc (fun _ => hH) (fun _ => hgc) (fun _ => hgpos)
    (fun _ => hg1))] with t ht q hq
  change ∑ i, virtualValue g 0 H hg1 (t i) * q i ≤
    ∑ i, virtualValue g 0 H hg1 (t i) * scoreWinAlloc (fun j => t j - r) i
  by_cases hw : ∃ w, IsScoreWinner (fun j => t j - r) w
  · obtain ⟨w, hw⟩ := hw
    have hsum : ∑ i, virtualValue g 0 H hg1 (t i) * scoreWinAlloc (fun j => t j - r) i =
        virtualValue g 0 H hg1 (t w) := by
      rw [Finset.sum_eq_single w (fun j _ hj => by
          rw [scoreWinAlloc_of_not_isScoreWinner (fun hj' => hj (hj'.unique hw)), mul_zero])
        (fun h => absurd (Finset.mem_univ w) h), scoreWinAlloc_of_isScoreWinner hw, mul_one]
    have hle : ∀ j, virtualValue g 0 H hg1 (t j) ≤ virtualValue g 0 H hg1 (t w) := fun j =>
      hreg (ht j) (ht w) (by have := hw.2.1 j; simp only at this; linarith)
    have hw0 : 0 ≤ virtualValue g 0 H hg1 (t w) :=
      hpos _ (ht w) (by have := hw.1; simp only at this; linarith)
    rw [hsum]
    calc ∑ i, virtualValue g 0 H hg1 (t i) * q i ≤
          ∑ i, virtualValue g 0 H hg1 (t w) * q i :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hq.1 j)
      _ = virtualValue g 0 H hg1 (t w) * ∑ i, q i := (Finset.mul_sum _ _ _).symm
      _ ≤ virtualValue g 0 H hg1 (t w) := mul_le_of_le_one_right hw0 hq.2
  · have hall : ∀ j, t j ≤ r := by
      intro j
      by_contra hj
      exact hw (exists_isScoreWinner ⟨j, sub_pos.2 (not_le.1 hj)⟩)
    have hsum : ∑ i, virtualValue g 0 H hg1 (t i) * scoreWinAlloc (fun j => t j - r) i = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [scoreWinAlloc_of_not_isScoreWinner (fun hj => hw ⟨j, hj⟩), mul_zero]
    rw [hsum]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hneg _ (ht j) (hall j)) (hq.1 j)

/-- **Reserve and virtual-score auctions raise the same expected revenue** for independent,
identically distributed values with a continuous, strictly positive density `g` of mass one on
`[0, H]`, `H > 0`, whose virtual value is nondecreasing on `[0, H]`, nonpositive on `[0, r]` and
nonnegative on `(r, H]`. Their allocations may differ where the virtual value is flat. -/
theorem integral_sum_reservePay_eq_optimal (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) {r : ℝ}
    (hneg : ∀ t ∈ Icc 0 H, t ≤ r → virtualValue g 0 H hg1 t ≤ 0)
    (hpos : ∀ t ∈ Icc 0 H, r < t → 0 ≤ virtualValue g 0 H hg1 t) :
    ∫ t, ∑ i, reservePay r t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H))) =
      ∫ t, ∑ i, optimalPay (fun _ => g) (fun _ => H) (fun _ => hg1) t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H))) :=
  le_antisymm
    (integral_sum_pay_le_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)
      (isFeasibleBICIR_scoreAuction (measurable_reserveScore r) (monotone_reserveScore r)
        (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hg1)))
    (integral_sum_pay_le_reserve hH hgc hgpos hreg hneg hpos
      (isFeasibleBICIR_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)))

/-- **The virtual value of `g` has a zero** in `(0, H)` when `g` is continuous and strictly
positive on `[0, H]`, `H > 0`, with mass one: it is `-1 / g 0 < 0` at `0` and `H` at `H`. -/
theorem exists_virtualValue_eq_zero (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) : ∃ r ∈ Ioo 0 H, virtualValue g 0 H hg1 r = 0 := by
  have hg0 := hgpos 0 ⟨le_rfl, hH.le⟩
  have h0 : virtualValue g 0 H hg1 0 < 0 := by
    unfold virtualValue
    simp only [intervalIntegral.integral_same, sub_zero, zero_sub, neg_lt_zero]
    exact div_pos one_pos hg0
  have hHv : virtualValue g 0 H hg1 H = H := by
    unfold virtualValue
    rw [hg1]
    simp
  have hφc : ContinuousOn (fun t => virtualValue g 0 H hg1 t) (Icc 0 H) :=
    (continuous_score (f := fun _ : Fin 1 => g) (h := fun _ => H) (hf1 := fun _ => hg1)
      (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) 0).continuousOn.congr
      fun t ht => (score_of_mem (f := fun _ : Fin 1 => g) (h := fun _ => H)
        (hf1 := fun _ => hg1) 0 ht).symm
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hH.le hφc ⟨h0, by rw [hHv]; exact hH⟩
  exact ⟨r, hr, hr0⟩

/-- **A reserve for weak regularity.** If `g` is continuous and strictly positive on `[0, H]`,
`H > 0`, with mass one, and its virtual value is nondecreasing on `[0, H]`, some `r ∈ (0, H)`
makes the virtual value nonpositive on `[0, r]` and nonnegative on `(r, H]`, as
`integral_sum_pay_le_reserve` requires. The proof takes `r` to be a zero of the virtual value. -/
theorem exists_reserve (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    ∃ r ∈ Ioo 0 H, (∀ t ∈ Icc 0 H, t ≤ r → virtualValue g 0 H hg1 t ≤ 0) ∧
      ∀ t ∈ Icc 0 H, r < t → 0 ≤ virtualValue g 0 H hg1 t := by
  obtain ⟨r, hr, h0⟩ := exists_virtualValue_eq_zero (hg1 := hg1) hH hgc hgpos
  have hrI : r ∈ Icc 0 H := Ioo_subset_Icc_self hr
  refine ⟨r, hr, fun t ht htr => ?_, fun t ht hrt => ?_⟩
  · exact (hreg ht hrI htr).trans_eq h0
  · exact h0.symm.trans_le (hreg hrI ht hrt.le)

/-- **Strict regularity: the virtual-score auction is the reserve auction** at every profile
of the support box `[0, H]ⁿ`, with the least-index tie policy, when the virtual value of `g` is
strictly increasing on `[0, H]` and `r ∈ [0, H]` is its zero (Myerson 1981, §5). -/
theorem optimalAlloc_eq_reserveAlloc (hstrict : StrictMonoOn (virtualValue g 0 H hg1) (Icc 0 H))
    {r : ℝ} (hr : r ∈ Icc 0 H) (hφr : virtualValue g 0 H hg1 r = 0) {t : Fin n → ℝ}
    (ht : ∀ j, t j ∈ Icc 0 H) :
    optimalAlloc (fun _ => g) (fun _ => H) (fun _ => hg1) t = reserveAlloc r t := by
  funext i
  have hs : ∀ j, score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) j (t j) =
      virtualValue g 0 H hg1 (t j) := fun j => score_of_mem j (ht j)
  have hle : ∀ j k, score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) j (t j) ≤
      score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) k (t k) ↔ t j - r ≤ t k - r := by
    intro j k
    rw [hs, hs, sub_le_sub_iff_right]
    exact hstrict.le_iff_le (ht j) (ht k)
  have hlt : ∀ j k, score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) j (t j) <
      score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) k (t k) ↔ t j - r < t k - r := by
    intro j k
    rw [← not_le, ← not_le, hle k j]
  have hpos : ∀ j, 0 < score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) j (t j) ↔
      0 < t j - r := by
    intro j
    have hl := hstrict.lt_iff_lt hr (ht j)
    rw [hφr] at hl
    rw [hs, sub_pos]
    exact hl
  have hiff : IsScoreWinner (fun j => score (fun _ : Fin n => g) (fun _ => H)
        (fun _ => hg1) j (t j)) i ↔ IsScoreWinner (fun j => t j - r) i := by
    unfold IsScoreWinner
    simp only [hle, hlt, hpos]
  change scoreWinAlloc _ i = scoreWinAlloc (fun j => t j - r) i
  by_cases hw : IsScoreWinner (fun j => t j - r) i
  · rw [scoreWinAlloc_of_isScoreWinner (hiff.2 hw), scoreWinAlloc_of_isScoreWinner hw]
  · rw [scoreWinAlloc_of_not_isScoreWinner (fun h => hw (hiff.1 h)),
      scoreWinAlloc_of_not_isScoreWinner hw]

/-- **Strict regularity: the virtual-score payment is the reserve payment** at every profile of
the support box `[0, H]ⁿ`, when the virtual value of `g` is strictly increasing on `[0, H]` and
`r ∈ [0, H]` is its zero. -/
theorem optimalPay_eq_reservePay (hstrict : StrictMonoOn (virtualValue g 0 H hg1) (Icc 0 H))
    {r : ℝ} (hr : r ∈ Icc 0 H) (hφr : virtualValue g 0 H hg1 r = 0) {t : Fin n → ℝ}
    (ht : ∀ j, t j ∈ Icc 0 H) (i : Fin n) :
    optimalPay (fun _ => g) (fun _ => H) (fun _ => hg1) t i = reservePay r t i := by
  have hcurve : ∀ z ∈ Icc 0 H,
      scoreAlloc (score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1)) (update t i z) i =
        scoreAlloc (reserveScore r) (update t i z) i := by
    intro z hz
    have hbox : ∀ j, update t i z j ∈ Icc 0 H := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [update_self]; exact hz
      · rw [update_of_ne hj]; exact ht j
    exact congrFun (optimalAlloc_eq_reserveAlloc hstrict hr hφr hbox) i
  have hint : ∫ z in (0 : ℝ)..t i,
      scoreAlloc (score (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1)) (update t i z) i =
        ∫ z in (0 : ℝ)..t i, scoreAlloc (reserveScore r) (update t i z) i :=
    intervalIntegral.integral_congr fun z hz => by
      rw [uIcc_of_le (ht i).1] at hz
      exact hcurve z ⟨hz.1, hz.2.trans (ht i).2⟩
  change t i * _ - _ = t i * _ - _
  beta_reduce
  rw [hcurve (t i) (ht i), hint]

/-- **Strict regularity: the virtual-score payment is `reservePrice r t i`**, the maximum of `r`
and all other reports, for the winner and `0` for every other bidder, at every profile of the
support box `[0, H]ⁿ`, when the virtual value of `g` is strictly increasing on `[0, H]` and
`r ∈ [0, H]` is its zero. -/
theorem optimalPay_eq_reservePrice_mul (hstrict : StrictMonoOn (virtualValue g 0 H hg1) (Icc 0 H))
    {r : ℝ} (hr : r ∈ Icc 0 H) (hφr : virtualValue g 0 H hg1 r = 0) {t : Fin n → ℝ}
    (ht : ∀ j, t j ∈ Icc 0 H) (i : Fin n) :
    optimalPay (fun _ => g) (fun _ => H) (fun _ => hg1) t i =
      reservePrice r t i * reserveAlloc r t i := by
  rw [optimalPay_eq_reservePay hstrict hr hφr ht i,
    reservePay_eq_reservePrice_mul hr.1 t i (ht i).1]

end Reserve

end MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
