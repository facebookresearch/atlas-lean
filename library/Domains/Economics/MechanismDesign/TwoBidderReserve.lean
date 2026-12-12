/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
public import MathlibExt.GameTheory.MechanismDesign.VCGTypeDomain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two bidders, two types: the second-price auction versus a reserve price

One indivisible item, two buyers and the type set `{1, 3}`, with independent, equally likely
types. Two direct mechanisms are compared, each pairing a sale outcome with a payment vector:

* the ordinary second-price auction, obtained as the VCG mechanism with Clarke pivot payments
  and a welfare-maximizing winner rule that breaks ties in favor of buyer `0`;
* the second-price auction with reserve price `r` (the case `r = 3` is the one compared), which
  sells to the highest bidder, buyer `0` first in a tie, only if that bid is at least `r`, at
  the price `max r (other bid)`.

Incentives and participation are the existing predicates `IsDominantStrategyIncentiveCompatible`
and `IsExPostIndividuallyRational` for the quasi-linear utility `Taxation.quasilinearUtility` on
the type domain, so every report in `{1, 3}` is a possible deviation. For the ordinary auction both
facts are derived from the VCG theorem restricted to types
(`VCG.isDominantStrategyIncentiveCompatible_groves`) and from the Clarke pivot lemma
(`VCG.isExPostIndividuallyRational_clarke`).

The ordinary auction has expected revenue `3 / 2` and expected welfare `5 / 2`; the reserve
price `3` has expected revenue `9 / 4` and expected welfare `9 / 4`. The reserve raises more
revenue and the ordinary auction is more efficient, both strictly. Nothing here claims that the
reserve price `3` maximizes revenue among all mechanisms: it is compared with one benchmark only,
and VCG is a welfare benchmark, not a revenue optimum by definition.

## Main results

* `secondPrice_eq_vcg`: the ordinary second-price auction is the VCG mechanism with Clarke
  pivot payments and the winner rule `VCG.welfareChoice 0 1` on the two-buyer type domain.
* `secondPrice_isDominantStrategyIncentiveCompatible`,
  `secondPrice_isExPostIndividuallyRational`: the ordinary auction is DSIC and ex-post IR.
* `reserve_isDominantStrategyIncentiveCompatible`, `reserve_isExPostIndividuallyRational`: the
  reserve auction is DSIC and ex-post IR for every reserve price `r`.
* `payoff_secondPrice`, `payoff_reserve_three`, `expectedSurplus_secondPrice`: profile payoffs;
  the reserve price `3` leaves every buyer a payoff of `0`.
* `expectedRevenue_secondPrice`, `expectedRevenue_reserve_three`, `expectedWelfare_secondPrice`,
  `expectedWelfare_reserve_three`: the values `3 / 2`, `9 / 4`, `5 / 2` and `9 / 4`.
* `revenue_secondPrice_lt_reserve`, `welfare_reserve_lt_secondPrice`: the strict differences.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.3.3, Definition 9.16, Theorem 9.17 and Lemma 9.20.
* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", *J. Finance* 16
  (1961), 8–37.
-/

@[expose] public section

namespace Domains.Economics.MechanismDesign.TwoBidderReserve

open Finset MathlibExt.GameTheory.MechanismDesign

/-! ### Two buyers with values in `{1, 3}` -/

/-- **A buyer's type.** The value of the item is `1` (low) or `3` (high). -/
inductive Value
  | low
  | high
  deriving DecidableEq

namespace Value

instance : Fintype Value := ⟨{low, high}, fun x => by cases x <;> simp⟩

/-- **The value of a type**: `low ↦ 1` and `high ↦ 3`. -/
def toReal : Value → ℝ
  | low => 1
  | high => 3

@[simp] theorem toReal_low : low.toReal = 1 := rfl

@[simp] theorem toReal_high : high.toReal = 3 := rfl

/-- **Values are nonnegative**: `0 ≤ 1` and `0 ≤ 3`. -/
theorem toReal_nonneg (x : Value) : 0 ≤ x.toReal := by
  cases x <;> norm_num

/-- **The type set is `{low, high}`**: the universe of `Value` has exactly these two elements. -/
theorem univ_eq : (univ : Finset Value) = {low, high} := rfl

/-- **Sum over the two types**: `∑ x, g x = g low + g high` for every real function `g`. -/
theorem sum_univ (g : Value → ℝ) : ∑ x, g x = g low + g high := by
  rw [univ_eq, sum_pair (by decide)]

end Value

open Value

/-- **The other buyer**: `other 0 = 1` and `other 1 = 0`. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl

@[simp] theorem other_one : other 1 = 0 := rfl

/-- **A two-buyer profile is the pair of its entries.** -/
theorem profile_eq (θ : Fin 2 → Value) : θ = ![θ 0, θ 1] := by
  funext j; fin_cases j <;> rfl

/-- **Prior on a type.** Each type, `low` (value `1`) and `high` (value `3`), has probability
`1 / 2`. -/
noncomputable def typeProb (_ : Value) : ℝ := 1 / 2

/-- **Independent prior.** The probability of a type profile is the product of the buyers'
type probabilities: the two types are independent and identically distributed. -/
noncomputable def prior (θ : Fin 2 → Value) : ℝ := ∏ i, typeProb (θ i)

/-- **Every profile has probability `1 / 4`.** -/
theorem prior_eq (θ : Fin 2 → Value) : prior θ = 1 / 4 := by
  simp only [prior, typeProb, Fin.prod_univ_two]
  norm_num

/-- **Expectation over type profiles**: `expect g = ∑ θ, prior θ * g θ`, the expected value of
`g` when the two buyers' values are independent, each `1` or `3` with probability `1 / 2`. -/
noncomputable def expect (g : (Fin 2 → Value) → ℝ) : ℝ := ∑ θ, prior θ * g θ

/-- **Expectation as an average of the four profiles**: each of `(1, 1)`, `(1, 3)`, `(3, 1)` and
`(3, 3)` has probability `1 / 4`. -/
theorem expect_eq (g : (Fin 2 → Value) → ℝ) :
    expect g = (g ![low, low] + g ![low, high] + g ![high, low] + g ![high, high]) / 4 := by
  have hs : ∀ q : Value × Value, (finTwoArrowEquiv Value).symm q = ![q.1, q.2] := fun _ => rfl
  unfold expect
  rw [← (finTwoArrowEquiv Value).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Value.sum_univ, prior_eq, hs]
  ring

/-- **The prior is normalized**: the four profile probabilities `1 / 4` sum to `1`. -/
theorem expect_one : expect (fun _ => 1) = 1 := by
  rw [expect_eq]; norm_num

/-! ### The ordinary second-price auction as a VCG mechanism -/

/-- **Single-item valuation of a type.** Buyer `i` of type `x` values the alternative "buyer `a`
wins" at `x.toReal` (`1` or `3`) if it is the winner, `a = i`, and at `0` if it is not. -/
def saleValue (i : Fin 2) (x : Value) (a : Fin 2) : ℝ := if a = i then x.toReal else 0

/-- **Ordinary second-price winner.** The higher bidder wins; buyer `0` wins a tie. -/
noncomputable def secondPriceWinner (θ : Fin 2 → Value) : Fin 2 :=
  if (θ 1).toReal ≤ (θ 0).toReal then 0 else 1

/-- **Ordinary second-price payment.** The winner pays the other bid; the loser pays nothing. -/
noncomputable def secondPricePayment (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if secondPriceWinner θ = i then (θ (other i)).toReal else 0

/-- **The ordinary second-price auction** as a direct mechanism: the sale outcome paired with
the payment vector. -/
noncomputable def secondPrice (θ : Fin 2 → Value) : Fin 2 × (Fin 2 → ℝ) :=
  (secondPriceWinner θ, secondPricePayment θ)

/-- **Welfare of a winner**: the welfare of "buyer `a` wins" is buyer `a`'s value. -/
theorem welfare_saleValue (θ : Fin 2 → Value) (a : Fin 2) :
    VCG.welfare (VCG.ofTypes saleValue θ) a = (θ a).toReal := by
  simp only [VCG.welfare_fin_two, VCG.ofTypes, saleValue]
  fin_cases a <;> simp

/-- **Others' welfare of a winner**: `0` if `i` wins, the winner's value otherwise. -/
theorem othersWelfare_saleValue (θ : Fin 2 → Value) (i a : Fin 2) :
    VCG.othersWelfare (VCG.ofTypes saleValue θ) i a = if a = i then 0 else (θ a).toReal := by
  have h := VCG.welfare_eq (VCG.ofTypes saleValue θ) i a
  rw [welfare_saleValue] at h
  simp only [VCG.ofTypes, saleValue] at h
  split_ifs at h ⊢ with ha
  · subst ha; linarith
  · linarith

/- Maximum over two alternatives, used to evaluate the Clarke pivot term. -/
private theorem sup'_fin_two (g : Fin 2 → ℝ) : univ.sup' univ_nonempty g = max (g 0) (g 1) := by
  apply le_antisymm
  · refine sup'_le _ _ fun b _ => ?_
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' g (mem_univ 0)) (le_sup' g (mem_univ 1))

/-- **The ordinary second-price auction is VCG with Clarke pivot payments.** On the two-buyer
type domain, the welfare-maximizing winner `VCG.welfareChoice 0 1` (buyer `0` first in a tie)
is the second-price winner and the Clarke pivot payment is the second-price payment. -/
theorem secondPrice_eq_vcg :
    VCG.direct (VCG.welfareChoice 0 1)
        (VCG.grovesPayment (VCG.welfareChoice 0 1) VCG.clarkePivot) saleValue =
      secondPrice := by
  funext θ
  have hw : VCG.welfareChoice 0 1 (VCG.ofTypes saleValue θ) = secondPriceWinner θ := by
    by_cases h : (θ 1).toReal ≤ (θ 0).toReal
    · rw [VCG.welfareChoice_eq_left (by simpa only [welfare_saleValue] using h)]
      simp only [secondPriceWinner, h, ↓reduceIte]
    · rw [VCG.welfareChoice_eq_right (by simpa only [welfare_saleValue] using lt_of_not_ge h)]
      simp only [secondPriceWinner, h, ↓reduceIte]
  refine Prod.ext hw (funext fun i => ?_)
  change VCG.grovesPayment (VCG.welfareChoice 0 1) VCG.clarkePivot (VCG.ofTypes saleValue θ) i =
    secondPricePayment θ i
  rw [profile_eq θ] at hw ⊢
  simp only [VCG.grovesPayment, VCG.clarkePivot, sup'_fin_two, othersWelfare_saleValue, hw,
    secondPricePayment, secondPriceWinner]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;> norm_num

/-- **The ordinary second-price auction is DSIC on the type domain**, as an instance of the VCG
theorem (Nisan 2007, Theorem 9.17). -/
theorem secondPrice_isDominantStrategyIncentiveCompatible :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility saleValue) secondPrice := by
  rw [← secondPrice_eq_vcg]
  exact VCG.isDominantStrategyIncentiveCompatible_groves
    (VCG.welfare_le_welfareChoice (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩))
    VCG.clarkePivot_independent saleValue

/-- **The ordinary second-price auction is ex-post IR on the type domain**, from the Clarke
pivot lemma (Nisan 2007, Lemma 9.20). -/
theorem secondPrice_isExPostIndividuallyRational :
    IsExPostIndividuallyRational (Taxation.quasilinearUtility saleValue) secondPrice := by
  rw [← secondPrice_eq_vcg]
  refine VCG.isExPostIndividuallyRational_clarke
    (VCG.welfare_le_welfareChoice (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩)) fun i x a => ?_
  simp only [saleValue]
  split_ifs
  · exact toReal_nonneg _
  · exact le_rfl

/-! ### The second-price auction with a reserve price -/

/-- **Valuation of a type over sale outcomes.** Buyer `i` of type `x` values the outcome `o` at
`x.toReal` (`1` or `3`) if it wins, `o = some i`, and at `0` if the other buyer wins or the item
is not sold (`o = none`). -/
def reserveValue (i : Fin 2) (x : Value) (o : Option (Fin 2)) : ℝ :=
  if o = some i then x.toReal else 0

/-- **Reserve winner.** The higher bidder, buyer `0` first in a tie, gets the item if that bid is
at least the reserve price `r`; otherwise the item is not sold. -/
noncomputable def reserveWinner (r : ℝ) (θ : Fin 2 → Value) : Option (Fin 2) :=
  if (θ 1).toReal ≤ (θ 0).toReal then (if r ≤ (θ 0).toReal then some 0 else none)
  else (if r ≤ (θ 1).toReal then some 1 else none)

/-- **Reserve payment.** The winner pays `max r (other bid)`, the larger of the reserve price and
the other bid; a buyer who does not win, and every buyer when the item is not sold, pays `0`. -/
noncomputable def reservePayment (r : ℝ) (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if reserveWinner r θ = some i then max r (θ (other i)).toReal else 0

/-- **The reserve auction** as a direct mechanism: the sale outcome paired with the payment
vector. -/
noncomputable def reserve (r : ℝ) (θ : Fin 2 → Value) : Option (Fin 2) × (Fin 2 → ℝ) :=
  (reserveWinner r θ, reservePayment r θ)

/-- **The reserve auction is DSIC on the type domain**, for every reserve price `r`. -/
theorem reserve_isDominantStrategyIncentiveCompatible (r : ℝ) :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility reserveValue)
      (reserve r) := by
  intro i θ x
  rw [profile_eq θ]
  by_cases h1 : r ≤ 1 <;> by_cases h3 : r ≤ 3 <;>
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;> cases x <;>
    simp [Taxation.quasilinearUtility, reserve, reserveValue, reserveWinner, reservePayment,
      max_def, h1, h3] <;>
    linarith

/-- **The reserve auction is ex-post IR on the type domain**, for every reserve price `r`. -/
theorem reserve_isExPostIndividuallyRational (r : ℝ) :
    IsExPostIndividuallyRational (Taxation.quasilinearUtility reserveValue) (reserve r) := by
  intro i θ
  rw [profile_eq θ]
  by_cases h1 : r ≤ 1 <;> by_cases h3 : r ≤ 3 <;>
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    simp [Taxation.quasilinearUtility, reserve, reserveValue, reserveWinner, reservePayment,
      max_def, h1, h3]

/-! ### Welfare and revenue -/

/-- **Realized welfare of the ordinary auction**: the winner's value. -/
noncomputable def secondPriceWelfare (θ : Fin 2 → Value) : ℝ := (θ (secondPriceWinner θ)).toReal

/-- **Realized revenue of the ordinary auction**: the sum of the payments. -/
noncomputable def secondPriceRevenue (θ : Fin 2 → Value) : ℝ := ∑ i, secondPricePayment θ i

/-- **Realized welfare of the reserve auction**: the winner's value, `0` if unsold. -/
noncomputable def reserveWelfare (r : ℝ) (θ : Fin 2 → Value) : ℝ :=
  match reserveWinner r θ with
  | some i => (θ i).toReal
  | none => 0

/-- **Realized revenue of the reserve auction**: the sum of the payments. -/
noncomputable def reserveRevenue (r : ℝ) (θ : Fin 2 → Value) : ℝ := ∑ i, reservePayment r θ i

/-- **Payoffs in the ordinary auction.** For two buyers with values `1` or `3`, the winner keeps
its value minus the other bid, and the loser gets `0`. -/
theorem payoff_secondPrice (θ : Fin 2 → Value) (i : Fin 2) :
    Taxation.quasilinearUtility saleValue i (θ i) (secondPrice θ) =
      if secondPriceWinner θ = i then (θ i).toReal - (θ (other i)).toReal else 0 := by
  rw [profile_eq θ]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    norm_num [Taxation.quasilinearUtility, secondPrice, saleValue, secondPriceWinner,
      secondPricePayment]

/-- **The reserve price `3` leaves the buyers nothing.** For two buyers with values `1` or `3`,
every buyer's payoff is `0` at every profile: a buyer of value `3` who wins pays `3`, and a buyer
who does not win, including every buyer of value `1`, pays nothing. -/
theorem payoff_reserve_three (θ : Fin 2 → Value) (i : Fin 2) :
    Taxation.quasilinearUtility reserveValue i (θ i) (reserve 3 θ) = 0 := by
  rw [profile_eq θ]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    norm_num [Taxation.quasilinearUtility, reserve, reserveValue, reserveWinner, reservePayment]

/-- **Expected buyer surplus of the ordinary auction is `1`.** For two buyers with independent
values, each `1` or `3` with probability `1 / 2`, this is the gap between the expected welfare
`5 / 2` and the expected revenue `3 / 2`. -/
theorem expectedSurplus_secondPrice :
    expect (fun θ => ∑ i, Taxation.quasilinearUtility saleValue i (θ i) (secondPrice θ)) = 1 := by
  simp only [payoff_secondPrice, expect_eq, Fin.sum_univ_two]
  norm_num [secondPriceWinner]

/-- **Expected revenue of the ordinary auction is `3 / 2`** for two buyers with independent
values, each `1` or `3` with probability `1 / 2`. -/
theorem expectedRevenue_secondPrice : expect secondPriceRevenue = 3 / 2 := by
  rw [expect_eq]
  simp [secondPriceRevenue, secondPricePayment, secondPriceWinner]
  norm_num

/-- **Expected revenue of the reserve price `3` is `9 / 4`** for two buyers with independent
values, each `1` or `3` with probability `1 / 2`. -/
theorem expectedRevenue_reserve_three : expect (reserveRevenue 3) = 9 / 4 := by
  rw [expect_eq]
  simp [reserveRevenue, reservePayment, reserveWinner]
  norm_num

/-- **Expected welfare of the ordinary auction is `5 / 2`** for two buyers with independent
values, each `1` or `3` with probability `1 / 2`. -/
theorem expectedWelfare_secondPrice : expect secondPriceWelfare = 5 / 2 := by
  rw [expect_eq]
  simp [secondPriceWelfare, secondPriceWinner]
  norm_num

/-- **Expected welfare of the reserve price `3` is `9 / 4`** for two buyers with independent
values, each `1` or `3` with probability `1 / 2`. -/
theorem expectedWelfare_reserve_three : expect (reserveWelfare 3) = 9 / 4 := by
  rw [expect_eq]
  simp [reserveWelfare, reserveWinner]
  norm_num

/-- **The reserve price raises strictly more revenue**: `3 / 2 < 9 / 4` for two buyers with
independent values, each `1` or `3` with probability `1 / 2`. This compares two mechanisms; it
does not claim that the reserve price `3` is revenue-optimal. -/
theorem revenue_secondPrice_lt_reserve :
    expect secondPriceRevenue < expect (reserveRevenue 3) := by
  rw [expectedRevenue_secondPrice, expectedRevenue_reserve_three]; norm_num

/-- **The ordinary auction is strictly more efficient**: `9 / 4 < 5 / 2` for two buyers with
independent values, each `1` or `3` with probability `1 / 2`. -/
theorem welfare_reserve_lt_secondPrice :
    expect (reserveWelfare 3) < expect secondPriceWelfare := by
  rw [expectedWelfare_secondPrice, expectedWelfare_reserve_three]; norm_num

end Domains.Economics.MechanismDesign.TwoBidderReserve
