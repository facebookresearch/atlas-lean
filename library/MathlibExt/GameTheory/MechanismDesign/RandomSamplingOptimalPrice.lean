/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.DigitalGoodsBenchmark
public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulness
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The random sampling optimal price auction for digital goods

The random sampling optimal price auction (RSOP) for a digital good splits the bidders `ι`
uniformly at random into two sides `S` and `Sᶜ`, that is, each bidder joins `S` by an
independent fair coin. It computes the optimal single price of each side from that side's bids
alone and offers it to every bidder on the other side.

Conventions, fixed here once and used by every statement:

* **Buying at equality.** A bidder offered the price `p` buys iff `p ≤` its bid, and then pays
  `p`.
* **Optimal sample price and its ties.** The price of a nonempty sample `T` is the largest bid
  of `T` among those that maximize the sample revenue `p · #{j ∈ T | p ≤ bⱼ}`
  (`samplePrice`, `samplePrice_isGreatest`).
* **Empty sample.** An empty sample posts no price, and nobody on the other side buys
  (`samplePrice_empty`).

`mechanism S` is the auction for one realization `S` of the coins, as a
`QuasilinearMechanism`. The price offered to a bidder is computed from the other side only
(`facedPrice_update`). On nonnegative values and reports, each realization is DSIC and
individually rational, and a zero report pays zero (`mechanism_isDSIC`,
`mechanism_isIndividuallyRational`, `mechanism_isNormalized`).
The uniform mixture `rsop` on that domain is universally truthful (`rsop_isUniversallyTruthful`).
The realization payments and `expectedRevenue`, their total averaged over the `2 ^ |ι|`
realizations, also accept signed bids; a negative offer can make a zero bidder's payment negative.

## Two bids

For any real bids `x` and `y`, expected revenue is half the smaller bid if they differ, and
the common bid if they agree (`expectedRevenue_fin_two`). Each unsplit outcome earns zero;
in each of the two separated outcomes, the higher bidder buys at the lower bid, or both buy
at the common bid when they tie. For `x > y ≥ 0` this gives `y/2 = F⁽²⁾/4`
(`expectedRevenue_of_lt`). Two equal **nonnegative** bids `y` give expected revenue `y`,
half of `F⁽²⁾ = 2y` (`expectedRevenue_of_eq`). The benchmark includes the outside option of
zero: equal negative bids have negative expected revenue but `F⁽²⁾ = 0`. The fourfold bound holds
on nonnegative profiles with at most two bidders (`fourfold_of_card_le_two`), with equality for
two distinct bids.

## The open fourfold bound

`FourfoldBound` states `F⁽²⁾ ≤ 4 E[RSOP]` for every finite nonnegative profile. It is a
definition, never a hypothesis of any theorem in this file. Alaei, Malekian and Srinivasan
leave the general fourfold conjecture open. They prove the factor `4`
when at least six bidders win at the optimal price and the factor `4.68` in general; their tie
and sampling conventions should be compared with the ones above before either bound is
transferred to this exact mechanism.

## References

* J. D. Hartline and A. R. Karlin, "Profit maximization in mechanism design", Chapter 13 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §13.4.
* A. V. Goldberg, J. D. Hartline, A. R. Karlin, M. Saks and A. Wright, "Competitive auctions",
  *Games and Economic Behavior* 55 (2006), 242–269.
* S. Alaei, A. Malekian and A. Srinivasan, "On random sampling auctions for digital goods",
  arXiv:1303.4438; *ACM Transactions on Economics and Computation* (2014),
  doi:10.1145/2517148.
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- **Digital-goods allocations.** Every bidder receives zero or one copy. -/
def digitalGoodsAllocations (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

namespace RandomSampling

variable {ι : Type*}

/-- **Sample revenue.** At price `p`, the revenue from sample `T` is `p` times the number of
bidders in `T` whose bids are at least `p`. -/
noncomputable def sampleRevenue (T : Finset ι) (b : ι → ℝ) (p : ℝ) : ℝ := by
  classical
  exact p * #(T.filter fun j => p ≤ b j)

/-- **Revenue-maximizing sample prices.** The bid prices that maximize sample revenue among
all bids in `T`. -/
noncomputable def optimalPrices (T : Finset ι) (b : ι → ℝ) : Finset ℝ := by
  classical
  exact (T.image b).filter fun p => ∀ q ∈ T.image b, sampleRevenue T b q ≤ sampleRevenue T b p

/-- **The optimal sample price.** For nonempty `T`, return the largest bid among those that
maximize revenue over bid prices in `T`. For empty `T`, return no price. -/
noncomputable def samplePrice (T : Finset ι) (b : ι → ℝ) : Option ℝ :=
  if h : (optimalPrices T b).Nonempty then some ((optimalPrices T b).max' h) else none

theorem mem_optimalPrices {T : Finset ι} {b : ι → ℝ} {p : ℝ} :
    p ∈ optimalPrices T b ↔
      p ∈ T.image b ∧ ∀ q ∈ T.image b, sampleRevenue T b q ≤ sampleRevenue T b p := by
  classical
  unfold optimalPrices
  rw [mem_filter]

theorem optimalPrices_nonempty {T : Finset ι} (b : ι → ℝ) (hT : T.Nonempty) :
    (optimalPrices T b).Nonempty := by
  obtain ⟨p, hp, hmax⟩ := (T.image b).exists_max_image (sampleRevenue T b) (hT.image b)
  exact ⟨p, mem_optimalPrices.mpr ⟨hp, hmax⟩⟩

@[simp] theorem samplePrice_empty (b : ι → ℝ) : samplePrice ∅ b = none := by
  have h : optimalPrices (∅ : Finset ι) b = ∅ := by
    ext p
    simp [mem_optimalPrices]
  simp [samplePrice, h]

/-- If `samplePrice T b` returns a price `p`, then `p` is the largest bid among those that
maximize revenue over the bids in `T`. -/
theorem samplePrice_isGreatest {T : Finset ι} {b : ι → ℝ} {p : ℝ}
    (h : samplePrice T b = some p) : IsGreatest (optimalPrices T b : Set ℝ) p := by
  unfold samplePrice at h
  split_ifs at h with hne
  cases h
  exact ⟨max'_mem _ hne, fun q hq => le_max' _ q hq⟩

theorem samplePrice_mem {T : Finset ι} {b : ι → ℝ} {p : ℝ} (h : samplePrice T b = some p) :
    ∃ j ∈ T, b j = p := by
  have := (mem_optimalPrices.mp (samplePrice_isGreatest h).1).1
  simpa using this

theorem samplePrice_isSome {T : Finset ι} (b : ι → ℝ) (hT : T.Nonempty) :
    ∃ p, samplePrice T b = some p :=
  ⟨_, dite_eq_left (optimalPrices_nonempty b hT)⟩

@[simp] theorem samplePrice_singleton (b : ι → ℝ) (j : ι) : samplePrice {j} b = some (b j) := by
  obtain ⟨p, hp⟩ := samplePrice_isSome b (singleton_nonempty j)
  obtain ⟨k, hk, rfl⟩ := samplePrice_mem hp
  rw [mem_singleton.mp hk] at hp
  exact hp

/-- **The sample price reads only the sample's bids.** -/
theorem samplePrice_congr {T : Finset ι} {b b' : ι → ℝ} (h : ∀ j ∈ T, b j = b' j) :
    samplePrice T b = samplePrice T b' := by
  classical
  have himg : T.image b = T.image b' := image_congr fun j hj => h j hj
  have hrev (p : ℝ) : sampleRevenue T b p = sampleRevenue T b' p := by
    unfold sampleRevenue
    congr 2
    exact congrArg card (filter_congr fun j hj => by rw [h j hj])
  have hopt : optimalPrices T b = optimalPrices T b' := by
    ext p
    simp only [mem_optimalPrices, himg, hrev]
  unfold samplePrice
  simp only [hopt]

variable [Fintype ι] [DecidableEq ι]

/-- **The price offered to bidder `i`** in the realization `S`: the optimal price of the other
side. -/
noncomputable def facedPrice (S : Finset ι) (b : ι → ℝ) (i : ι) : Option ℝ :=
  if i ∈ S then samplePrice Sᶜ b else samplePrice S b

/-- **Own-bid independence.** The price offered to bidder `i` does not depend on its bid. -/
theorem facedPrice_update (S : Finset ι) (b : ι → ℝ) (i : ι) (z : ℝ) :
    facedPrice S (Function.update b i z) i = facedPrice S b i := by
  unfold facedPrice
  split_ifs with hi
  · exact samplePrice_congr fun j hj =>
      Function.update_of_ne (fun he => (mem_compl.mp hj) (by subst he; exact hi)) z b
  · exact samplePrice_congr fun j hj =>
      Function.update_of_ne (fun he => hi (by subst he; exact hj)) z b

/-- **Allocation for one realization.** Bidder `i` gets a copy iff it is offered a price at
most its bid. -/
noncomputable def alloc (S : Finset ι) (b : ι → ℝ) (i : ι) : ℝ :=
  (facedPrice S b i).elim 0 fun p => if p ≤ b i then 1 else 0

/-- **Payments for one realization.** A buyer pays the price it is offered. -/
noncomputable def pay (S : Finset ι) (b : ι → ℝ) (i : ι) : ℝ :=
  (facedPrice S b i).elim 0 fun p => if p ≤ b i then p else 0

/-- **The auction for one realization `S`.** A bidder buys one copy at the opposite sample's
price if that sample offers a price at most the bidder's bid. It pays the offered price if it
buys; otherwise it receives no copy and pays zero. -/
noncomputable def mechanism (S : Finset ι) :
    QuasilinearMechanism ι (digitalGoodsAllocations ι) where
  alloc := alloc S
  pay := pay S
  alloc_mem b _ i := by
    unfold alloc
    cases facedPrice S b i with
    | none => exact Or.inl rfl
    | some p =>
      by_cases h : p ≤ b i
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])

private theorem utility_update (S : Finset ι) (i : ι) (v z : ℝ) (b : ι → ℝ) :
    (mechanism S).utility i v (Function.update b i z) =
      (facedPrice S b i).elim 0 fun p => if p ≤ z then v - p else 0 := by
  change v * alloc S _ i - pay S _ i = _
  unfold alloc pay
  rw [facedPrice_update, Function.update_self]
  cases facedPrice S b i with
  | none => simp
  | some p =>
    by_cases h : p ≤ z
    · simp [h]
    · simp [h]

/-- **Every realization is DSIC on nonnegative values and reports.** At the price fixed by
the other sample, reporting the true value buys exactly when buying is weakly profitable. -/
theorem mechanism_isDSIC (S : Finset ι) : (mechanism S).IsDSIC := by
  intro i v z b _ _ _
  rw [utility_update, utility_update]
  cases facedPrice S b i with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim]
    by_cases hz : p ≤ z <;> by_cases hv : p ≤ v <;> simp only [hz, hv, ite_true, ite_false]
    · exact le_rfl
    · linarith [not_le.mp hv]
    · exact sub_nonneg.mpr hv
    · exact le_rfl

/-- **Every realization is individually rational.** For nonnegative values and other bids,
a truthful bidder pays at most its value on a purchase and gets zero utility otherwise. -/
theorem mechanism_isIndividuallyRational (S : Finset ι) :
    (mechanism S).IsIndividuallyRational := by
  intro i v b _ _
  rw [utility_update]
  cases facedPrice S b i with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim]
    split_ifs with h
    · exact sub_nonneg.mpr h
    · exact le_rfl

/-- **Normalization on nonnegative reports.** Starting from a nonnegative bid profile,
setting any bidder's report to zero makes its payment zero. Any price it is offered is another
bidder's nonnegative bid, so it can buy only at price zero. -/
theorem mechanism_isNormalized (S : Finset ι) : (mechanism S).IsNormalized := by
  intro i b hb
  change pay S _ i = 0
  unfold pay
  rw [facedPrice_update, Function.update_self]
  rcases h : facedPrice S b i with _ | p
  · rfl
  · have hp : 0 ≤ p := by
      unfold facedPrice at h
      split_ifs at h
      · obtain ⟨j, -, rfl⟩ := samplePrice_mem h
        exact hb j
      · obtain ⟨j, -, rfl⟩ := samplePrice_mem h
        exact hb j
    simp only [Option.elim]
    split_ifs with h0
    · exact le_antisymm h0 hp
    · rfl

/-- **The uniform distribution on realizations**: every subset `S` of bidders has probability
`2 ^ -|ι|`, that is, every bidder joins `S` by an independent fair coin. -/
noncomputable def uniformRealization : PMF (Finset ι) :=
  PMF.ofFintype (fun _ => ((Fintype.card (Finset ι) : ℝ≥0∞))⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- **RSOP as a randomized mechanism**: the uniform distribution over realizations, applied to
the nonnegative value reports. -/
noncomputable def rsop : RandomizedMechanism (fun _ : ι => ℝ≥0) ((ι → ℝ) × (ι → ℝ)) :=
  uniformRealization.map fun S => (mechanism S).toDirect

/-- **RSOP is universally truthful.** -/
theorem rsop_isUniversallyTruthful :
    RandomizedMechanism.IsUniversallyTruthful (rsop (ι := ι)) quasilinearUtility := by
  intro f hf
  rw [rsop, PMF.support_map] at hf
  obtain ⟨S, -, rfl⟩ := hf
  exact (QuasilinearMechanism.isDSIC_iff_isDominantStrategyIncentiveCompatible _).mp
    (mechanism_isDSIC S)

/-- **Revenue of one realization.** Sum the payments from all bidders on both sides, `S` and
its complement. Bidders who do not buy contribute zero. -/
noncomputable def revenue (S : Finset ι) (b : ι → ℝ) : ℝ :=
  ∑ i, pay S b i

/-- **Expected revenue of RSOP**: average the realized receipts over all `2 ^ |ι|` equally
likely splits. Signed bids are allowed, so this average can be negative. -/
noncomputable def expectedRevenue (b : ι → ℝ) : ℝ :=
  (∑ S : Finset ι, revenue S b) / 2 ^ Fintype.card ι

/-- The average is the uniform expectation over realizations. -/
theorem expectedRevenue_eq_uniform (b : ι → ℝ) :
    expectedRevenue b = ∑ S : Finset ι, (Fintype.card (Finset ι) : ℝ)⁻¹ * revenue S b := by
  rw [expectedRevenue, ← mul_sum, Fintype.card_finset, div_eq_inv_mul]
  push_cast
  rfl

theorem pay_nonneg (S : Finset ι) {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (i : ι) : 0 ≤ pay S b i := by
  unfold pay
  rcases h : facedPrice S b i with _ | p
  · exact le_rfl
  · simp only [Option.elim]
    split_ifs
    · unfold facedPrice at h
      split_ifs at h
      · obtain ⟨j, -, rfl⟩ := samplePrice_mem h
        exact hb j
      · obtain ⟨j, -, rfl⟩ := samplePrice_mem h
        exact hb j
    · exact le_rfl

/-! ## Two bids -/

private theorem univ_finset_fin_two :
    (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  decide

/-- **Expected revenue for two real bids `x` and `y`.** If they differ, it is half the smaller
bid; if they agree, it is the common bid. This formula also holds for signed bids. -/
theorem expectedRevenue_fin_two (x y : ℝ) :
    expectedRevenue ![x, y] = ((if y ≤ x then y else 0) + (if x ≤ y then x else 0)) / 2 := by
  have h0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have h1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have h01 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  unfold expectedRevenue revenue
  rw [univ_finset_fin_two, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [Fin.sum_univ_two, pay, facedPrice, h0, h1, h01, compl_empty, Fintype.card_fin]
  by_cases hxy : y ≤ x <;> by_cases hyx : x ≤ y <;> simp [hxy, hyx] <;> ring

/-- **Two distinct bids `x > y ≥ 0`**: the expected revenue is `y/2`, exactly a quarter of
`F⁽²⁾ = 2y`. -/
theorem expectedRevenue_of_lt {x y : ℝ} (hy : 0 ≤ y) (hxy : y < x) :
    expectedRevenue ![x, y] = y / 2 ∧ 4 * expectedRevenue ![x, y] = DigitalGoods.F2 ![x, y] := by
  have he : expectedRevenue ![x, y] = y / 2 := by
    rw [expectedRevenue_fin_two, ite_eq_left hxy.le, ite_eq_right (not_le.mpr hxy)]
    ring
  refine ⟨he, ?_⟩
  rw [he, DigitalGoods.F2_fin_two (hy.trans hxy.le) hy, min_eq_right hxy.le]
  ring

/-- **Two equal nonnegative bids `y`.** The expected revenue is `y`, half of `F⁽²⁾ = 2y`. -/
theorem expectedRevenue_of_eq {y : ℝ} (hy : 0 ≤ y) :
    expectedRevenue ![y, y] = y ∧ DigitalGoods.F2 ![y, y] = 2 * expectedRevenue ![y, y] := by
  have he : expectedRevenue ![y, y] = y := by
    rw [expectedRevenue_fin_two, ite_eq_left le_rfl]
    ring
  refine ⟨he, ?_⟩
  rw [he, DigitalGoods.F2_fin_two hy hy, min_self]

/-! ## The fourfold bound -/

/-- **The fourfold bound for RSOP**, a statement, not an assumption: for every finite
nonnegative bid profile, `F⁽²⁾ ≤ 4 · E[RSOP revenue]` with the conventions of this file. Its
status is recorded in the module documentation. -/
def FourfoldBound : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → DigitalGoods.F2 b ≤ 4 * expectedRevenue b

theorem fourfold_fin_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    DigitalGoods.F2 ![x, y] ≤ 4 * expectedRevenue ![x, y] := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [DigitalGoods.F2_fin_two hx hy, min_eq_left h.le, expectedRevenue_fin_two,
      ite_eq_right (not_le.mpr h), ite_eq_left h.le]
    linarith
  · rw [(expectedRevenue_of_eq hx).2]
    have hb2 : ∀ i : Fin 2, 0 ≤ (![x, x] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i <;> simpa using hx
    have hnn : 0 ≤ expectedRevenue (![x, x] : Fin 2 → ℝ) :=
      div_nonneg (sum_nonneg fun S _ => sum_nonneg fun i _ => pay_nonneg S hb2 i) (by positivity)
    linarith
  · exact ((expectedRevenue_of_lt hy h).2).symm.le

/-- **The fourfold bound with at most two bidders.** For any nonnegative profile `b` on
`Fin n` with `n ≤ 2`, `F⁽²⁾(b) ≤ 4 · E[RSOP revenue at b]`. -/
theorem fourfold_of_card_le_two {n : ℕ} (hn : n ≤ 2) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    DigitalGoods.F2 b ≤ 4 * expectedRevenue b := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h0 : DigitalGoods.F2 b = 0 :=
      DigitalGoods.benchmark_eq_zero_of_card_lt b (by rw [Fintype.card_fin]; exact h)
    rw [h0]
    have hnn : 0 ≤ expectedRevenue b :=
      div_nonneg (sum_nonneg fun S _ => sum_nonneg fun i _ => pay_nonneg S hb i) (by positivity)
    linarith
  · obtain rfl : n = 2 := le_antisymm hn h
    have hb2 : b = ![b 0, b 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hb2]
    exact fourfold_fin_two (hb 0) (hb 1)

end RandomSampling

end MathlibExt.GameTheory.MechanismDesign
