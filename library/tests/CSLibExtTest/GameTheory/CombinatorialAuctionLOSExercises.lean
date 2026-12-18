/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SingleMindedGreedyBound
public import CSLibExt.GameTheory.SingleMindedPayment
public import MathlibExt.GameTheory.MechanismDesign.MaximalInRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exercises: the greedy single-minded auction on the capstone market

Two goods `a = 0` and `b = 1` and three single-minded bidders: bidder `0` asks for `{a}` and
bidder `1` for `{b}`, each bidding `5`, and bidder `2` asks for `{a, b}`, bidding `8`. The tie
priority is the report-independent list `List.finRange 3`.

* Exercise 12.1. The greedy rule ranked by `bid / √|request|` accepts the pair bidder alone,
  since `8 / √2 > 5`, so its welfare is `8` while the optimum is `10`. The ratio `10 / 8` is
  within the `√m = √2` guarantee, as an instance of the canonical bound
  `Cslib.GameTheory.SingleMinded.optWelfare_le_sqrt_card_mul_greedyWelfare`; the greedy rule is
  not exact.
* Exercise 12.2. With the other reports fixed, bidder `0` wins exactly when its bid is at least
  `8 / √2 = 4 √2`, derived from the scan itself. The provider's removal-run price agrees: it is
  `4 √2` for bidder `0` and `5 √2` for the winning pair bidder, and by
  `Cslib.GameTheory.SingleMinded.losPrice_eq_criticalPrice` these are the critical bids. By
  `Cslib.GameTheory.SingleMinded.losUtility_le_truthful`, the overbid to `6` does not help
  bidder `0` under critical-value payments: it would win and pay `4 √2 > 5`.
* Exercise 12.3. Groves payments are not a fix for the greedy rule: whatever own-report
  independent pivot terms are used, bidder `0` with true value `5` gains by bidding `6`. The
  greedy rule is not maximal in any fixed range. By contrast, the rule that maximizes reported
  welfare over the fixed range of outcomes with at most one winner is incentive compatible with
  Groves payments, an instance of
  `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.isIncentiveCompatible`.

Reports are untrusted: every statement about a deviation quantifies over the reported profile,
and the payments are computed from reports only.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007, §11.2.3, Theorem 11.8 and Figure 11.1.
* Daniel Lehmann, Liadan Ita O'Callaghan and Yoav Shoham, "Truth revelation in approximately
  efficient combinatorial auctions", *Journal of the ACM* 49(5), 2002, Theorem 7.2.
-/

@[expose] public section

namespace CSLibExtTest.GameTheory.CombinatorialAuctionLOSExercises

open Finset
open Cslib.GameTheory.SingleMinded
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MaximalInRange
open MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker
  (price blockerScore_cons blockerScore_nil)

/-- Requests: `{a}`, `{b}` and `{a, b}`. -/
def reqs : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]

/-- Bids with bidder `0` bidding `b`: `(b, 5, 8)`. -/
noncomputable def bidsOf (b : ℝ) : Fin 3 → ℝ := ![b, 5, 8]

/-- The truthful bids `(5, 5, 8)`. -/
noncomputable def bids : Fin 3 → ℝ := bidsOf 5

theorem finRange_three : List.finRange 3 = [0, 1, 2] := by decide

theorem reqs_nonempty : ∀ i ∈ List.finRange 3, (reqs i).Nonempty := by
  intro i _
  fin_cases i <;> simp [reqs]

/-! ### Ranking and the greedy run -/

theorem rankKey_zero (b : ℝ) : rankKey reqs (bidsOf b) 0 = b * |b| := by
  simp [rankKey, bidsOf, reqs]

theorem rankKey_one (b : ℝ) : rankKey reqs (bidsOf b) 1 = 25 := by
  simp [rankKey, bidsOf, reqs]
  norm_num

theorem rankKey_two (b : ℝ) : rankKey reqs (bidsOf b) 2 = 32 := by
  have : (reqs 2).card = 2 := by decide
  simp only [rankKey, this]
  simp [bidsOf]
  norm_num

/-- The scan order for every bid of bidder `0`: bidder `0` goes first exactly when its key
`b |b|` reaches the pair's key `8² / 2 = 32`. -/
theorem scanOrder_bidsOf (b : ℝ) : scanOrder reqs (bidsOf b) (List.finRange 3) =
    if 32 ≤ b * |b| then [0, 2, 1] else if 25 ≤ b * |b| then [2, 0, 1] else [2, 1, 0] := by
  rw [finRange_three]
  simp only [scanOrder, rankInsert, Outranks, rankKey_one, rankKey_two]
  norm_num
  simp only [rankInsert, Outranks, rankKey_zero, rankKey_one, rankKey_two]
  split_ifs <;> rfl

/-- The greedy winners for every bid of bidder `0`. -/
theorem winners_bidsOf (b : ℝ) : winners reqs (bidsOf b) (List.finRange 3) =
    if 32 ≤ b * |b| then [0, 1] else [2] := by
  rw [winners, scanOrder_bidsOf]
  split_ifs <;> decide

/-! ### Exercise 12.1: the pair wins, welfare `8` against the optimum `10` -/

/-- The pair bidder's score `8 / √2` exceeds the single-good score `5`, via the provider's
equivalence between ranking keys and scores. -/
theorem score_zero_lt_score_two : score reqs bids 0 < score reqs bids 2 := by
  have h := (rankKey_le_rankKey_iff_score reqs bids 2 0).not
  rw [not_le, not_le] at h
  refine h.mp ?_
  rw [bids, rankKey_zero, rankKey_two]
  norm_num

theorem score_two : score reqs bids 2 = 8 / √2 := by
  have : (reqs 2).card = 2 := by decide
  simp [score, this, bids, bidsOf]

theorem five_lt_eight_div_sqrt_two : (5 : ℝ) < 8 / √2 := by
  have h := score_zero_lt_score_two
  rwa [score_two, show score reqs bids 0 = 5 by simp [score, bids, bidsOf, reqs]] at h

/-- The greedy rule accepts the pair bidder alone. -/
theorem winners_bids : winners reqs bids (List.finRange 3) = [2] := by
  have h : ¬(32 : ℝ) ≤ 5 * |5| := by norm_num [abs_of_pos]
  rw [bids, winners_bidsOf]
  simp only [h, ↓reduceIte]

theorem greedyWelfare_bids : greedyWelfare reqs bids (List.finRange 3) = 8 := by
  rw [greedyWelfare, winners_bids]
  simp [welfare, bids, bidsOf]

/-- Every feasible set of bidders is contained in `{0, 1}` or in `{2}`. -/
theorem subset_of_isFeasible : ∀ S : Finset (Fin 3), IsFeasible reqs S → S ⊆ {0, 1} ∨ S ⊆ {2} := by
  decide

theorem optWelfare_bids : optWelfare reqs bids (List.finRange 3) = 10 := by
  have hnn : ∀ i, 0 ≤ bids i := fun i => by fin_cases i <;> norm_num [bids, bidsOf]
  apply le_antisymm
  · obtain ⟨S, -, hS, h⟩ := exists_optWelfare_eq reqs bids (List.finRange 3)
    rw [h, welfare]
    rcases subset_of_isFeasible S hS with hs | hs
    · calc ∑ i ∈ S, bids i ≤ ∑ i ∈ ({0, 1} : Finset (Fin 3)), bids i :=
            sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hnn i
        _ = 10 := by norm_num [bids, bidsOf]
    · calc ∑ i ∈ S, bids i ≤ ∑ i ∈ ({2} : Finset (Fin 3)), bids i :=
            sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hnn i
        _ ≤ 10 := by norm_num [bids, bidsOf]
  · have h := welfare_le_optWelfare reqs bids (List.finRange 3) (S := {0, 1})
      (fun t _ => List.mem_finRange t) (by decide)
    refine le_trans (le_of_eq ?_) h
    norm_num [welfare, bids, bidsOf]

/-- The greedy rule is not exact on this market. -/
theorem greedyWelfare_lt_optWelfare :
    greedyWelfare reqs bids (List.finRange 3) < optWelfare reqs bids (List.finRange 3) := by
  rw [greedyWelfare_bids, optWelfare_bids]
  norm_num

/-- **The `√2` guarantee, as an instance of the canonical theorem.** -/
theorem optWelfare_le_sqrt_two_mul :
    optWelfare reqs bids (List.finRange 3) ≤ √2 * greedyWelfare reqs bids (List.finRange 3) := by
  have h := optWelfare_le_sqrt_card_mul_greedyWelfare reqs bids (List.finRange 3) reqs_nonempty
    (fun i _ => by fin_cases i <;> norm_num [bids, bidsOf])
  simpa using h

/-- Concretely `10 ≤ 8 √2`, with strict inequality: the guarantee is not tight here. -/
example : (10 : ℝ) < √2 * 8 := by
  have h := five_lt_eight_div_sqrt_two
  have hs : (0 : ℝ) < √2 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [lt_div_iff₀ hs] at h
  nlinarith

example : (10 : ℝ) ≤ √2 * 8 := by
  have h := optWelfare_le_sqrt_two_mul
  rwa [optWelfare_bids, greedyWelfare_bids] at h

/-! ### Exercise 12.2: the critical value of bidder `0` is `8 / √2 = 4 √2` -/

theorem eight_div_sqrt_two : (8 : ℝ) / √2 = 4 * √2 := by
  have hs : (0 : ℝ) < √2 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

/-- Bidder `0` wins exactly when it bids at least `8 / √2`, whatever real number it bids. -/
theorem mem_winners_iff (b : ℝ) :
    0 ∈ winners reqs (bidsOf b) (List.finRange 3) ↔ 8 / √2 ≤ b := by
  have hc : (4 * √2) * |4 * √2| = 32 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [abs_of_pos (by positivity)]
    nlinarith
  have key : 32 ≤ b * |b| ↔ 4 * √2 ≤ b := by
    rw [← hc]
    exact mul_abs_strictMono.le_iff_le
  rw [winners_bidsOf, eight_div_sqrt_two, ← key]
  split_ifs with h <;> simp [h]

/-- The truthful bid `5` loses and the overbid `6` wins. -/
example : 0 ∉ winners reqs (bidsOf 5) (List.finRange 3) ∧
    0 ∈ winners reqs (bidsOf 6) (List.finRange 3) := by
  rw [mem_winners_iff, mem_winners_iff, eight_div_sqrt_two]
  have hs : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-! ### Exercise 12.2, continued: the provider's critical prices -/

theorem nodup_finRange_three : (List.finRange 3).Nodup := List.nodup_finRange 3

theorem winners_erase_zero : winners reqs bids ((List.finRange 3).erase 0) = [2] := by
  rw [show (List.finRange 3).erase 0 = [1, 2] by decide, winners]
  simp only [scanOrder, rankInsert, Outranks, bids, rankKey_one, rankKey_two]
  norm_num
  decide

theorem winners_erase_two : winners reqs bids ((List.finRange 3).erase 2) = [0, 1] := by
  rw [show (List.finRange 3).erase 2 = [0, 1] by decide, winners]
  simp only [scanOrder, rankInsert, Outranks, bids, rankKey_zero, rankKey_one]
  norm_num
  decide

theorem score_zero : score reqs bids 0 = 5 := by simp [score, bids, bidsOf, reqs]

theorem score_one : score reqs bids 1 = 5 := by simp [score, bids, bidsOf, reqs]

/-- Without bidder `0`, the pair wins and blocks `{a}`: bidder `0`'s price is `8 / √2 = 4 √2`. -/
theorem losPrice_zero : losPrice reqs bids (List.finRange 3) 0 {0} = 4 * √2 := by
  have hb : blockers reqs bids (List.finRange 3) 0 {0} = [2] := by
    rw [blockers, winners_erase_zero]
    decide
  rw [losPrice, hb, price, blockerScore_cons, blockerScore_nil, score_two,
    ← eight_div_sqrt_two]
  have h : (0 : ℝ) ≤ 8 / √2 := by positivity
  simp [max_eq_left h]

/-- Without the pair bidder, both single-good bidders win and block `{a, b}`: the pair's price
is `5 √2`, not bidder `0`'s `4 √2`. -/
theorem losPrice_two : losPrice reqs bids (List.finRange 3) 2 {0, 1} = 5 * √2 := by
  have hb : blockers reqs bids (List.finRange 3) 2 {0, 1} = [0, 1] := by
    rw [blockers, winners_erase_two]
    decide
  rw [losPrice, hb, price, blockerScore_cons, blockerScore_cons, blockerScore_nil, score_zero,
    score_one]
  norm_num

/-- **Bidder `0`'s critical bid is `4 √2`**, by the provider's theorem. It agrees with the
threshold `8 / √2` found directly from the scan in `mem_winners_iff`. -/
theorem criticalPrice_zero :
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice
      (losWins reqs bids (List.finRange 3) 0) {0} = 8 / √2 := by
  rw [← losPrice_eq_criticalPrice nodup_finRange_three (List.mem_finRange 0) (by simp),
    losPrice_zero, eight_div_sqrt_two]

/-- **The pair winner's critical bid is `5 √2`**, by the provider's theorem. -/
theorem criticalPrice_two :
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice
      (losWins reqs bids (List.finRange 3) 2) {0, 1} = 5 * √2 := by
  rw [← losPrice_eq_criticalPrice nodup_finRange_three (List.mem_finRange 2) (by simp),
    losPrice_two]

/-- The two thresholds differ. -/
example : 4 * √2 < 5 * √2 := by
  have : (0 : ℝ) < √2 := by positivity
  linarith

/-- The pair winner pays `5 √2`, which is below its bid `8`; the losing bidder `0` pays `0`. -/
theorem losPayment_two : losPayment reqs bids (List.finRange 3) 2 = 5 * √2 := by
  have h : (2 : Fin 3) ∈ winners reqs bids (List.finRange 3) := by
    rw [winners_bids]
    simp
  have h2 : reqs 2 = {0, 1} := rfl
  simp only [losPayment, h, ↓reduceIte, h2, losPrice_two]

example : 5 * √2 < (8 : ℝ) := by
  have h := five_lt_eight_div_sqrt_two
  have hs : (0 : ℝ) < √2 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [lt_div_iff₀ hs] at h
  nlinarith

example : losPayment reqs bids (List.finRange 3) 0 = 0 := by
  refine losPayment_of_notMem ?_
  rw [winners_bids]
  simp

/-- **Truthfulness at the overbid, by the provider's theorem.** Bidder `0` with true type
`({a}, 5)` does not gain by reporting `({a}, 6)` under critical-value payments. -/
theorem losUtility_overbid_le :
    losUtility (Function.update reqs 0 {0}) (Function.update bids 0 6) (List.finRange 3) 0 {0} 5 ≤
      losUtility (Function.update reqs 0 {0}) (Function.update bids 0 5) (List.finRange 3) 0
        {0} 5 :=
  losUtility_le_truthful nodup_finRange_three (List.mem_finRange 0) (by simp) (by simp)
    (by norm_num) (by norm_num)

/-- The overbid would win, at the critical price `4 √2`, which exceeds the true value `5`. -/
example : (5 : ℝ) < losPrice reqs bids (List.finRange 3) 0 {0} := by
  rw [losPrice_zero, ← eight_div_sqrt_two]
  exact five_lt_eight_div_sqrt_two

/-! ### Exercise 12.3: Groves payments on the greedy rule, and a fixed range -/

/-- Outcomes are sets of winners. A single-minded bidder values an outcome at its bid if it
wins and `0` otherwise. -/
def smv (b : Fin 3 → ℝ) (i : Fin 3) (W : Finset (Fin 3)) : ℝ := if i ∈ W then b i else 0

/-- The greedy rule on valuation reports: bidder `i`'s bid is read as its reported value for
winning alone. -/
noncomputable def greedyRule (v : Fin 3 → Finset (Fin 3) → ℝ) : Finset (Fin 3) :=
  (winners reqs (fun i => v i {i}) (List.finRange 3)).toFinset

/-- Bidder `0` overbids `6`. -/
noncomputable def overbid : Finset (Fin 3) → ℝ := smv (bidsOf 6) 0

theorem greedyRule_truth : greedyRule (smv bids) = {2} := by
  have : (fun i => smv bids i {i}) = bids := by
    funext i
    simp [smv]
  rw [greedyRule, this, winners_bids]
  rfl

theorem greedyRule_overbid : greedyRule (Function.update (smv bids) 0 overbid) = {0, 1} := by
  have : (fun i => Function.update (smv bids) 0 overbid i {i}) = bidsOf 6 := by
    funext i
    fin_cases i <;> simp [overbid, smv, bids, bidsOf]
  have h : (32 : ℝ) ≤ 6 * |6| := by norm_num [abs_of_pos]
  rw [greedyRule, this, winners_bidsOf]
  simp only [h, ↓reduceIte]
  decide

private theorem othersWelfare_eq (v : Fin 3 → Finset (Fin 3) → ℝ) (W : Finset (Fin 3)) :
    VCG.othersWelfare v 0 W = v 1 W + v 2 W := by
  have h := VCG.welfare_eq v 0 W
  rw [VCG.welfare, Fin.sum_univ_three] at h
  linarith

/-- **Groves payments do not make the greedy rule truthful.** For all pivot terms independent of
the own report, bidder `0` with true value `5` gains `2` by bidding `6`: truthfully it loses and
the others get `8`; after the overbid it wins `{a}` and the others get `5`. -/
theorem not_isIncentiveCompatible_greedyRule (h : Fin 3 → (Fin 3 → Finset (Fin 3) → ℝ) → ℝ)
    (hh : VCG.IndependentOfOwn h) :
    ¬VCG.IsIncentiveCompatible greedyRule (VCG.grovesPayment greedyRule h) := by
  intro hic
  have key := hic 0 (smv bids) overbid
  simp only [VCG.grovesPayment, hh 0 (smv bids) overbid, VCG.othersWelfare_update,
    greedyRule_truth, greedyRule_overbid, othersWelfare_eq] at key
  norm_num [smv, bids, bidsOf] at key

/-- **The greedy rule is not maximal in range.** For every fixed range, a rule into that range
that agrees with the greedy rule fails to maximize the truthful welfare: the overbid outcome
`{0, 1}` is in its range and has true welfare `10 > 8`. -/
theorem not_isMaximalInRange_greedyRule {R : Set (Finset (Fin 3))}
    (g : (Fin 3 → Finset (Fin 3) → ℝ) → R) (hg : ∀ v, (g v : Finset (Fin 3)) = greedyRule v) :
    ¬IsMaximalInRange R g := by
  intro hf
  have h := hf.welfare_le (smv bids) (Function.update (smv bids) 0 overbid)
  rw [hg, hg, greedyRule_truth, greedyRule_overbid, VCG.welfare, VCG.welfare,
    Fin.sum_univ_three, Fin.sum_univ_three] at h
  norm_num [smv, bids, bidsOf] at h

/-- **A fixed range.** The outcomes with at most one winner; it does not depend on reports. -/
def oneWinner : Set (Finset (Fin 3)) :=
  ((univ : Finset (Finset (Fin 3))).filter fun W => W.card ≤ 1 : Finset (Finset (Fin 3)))

instance : Fintype oneWinner :=
  inferInstanceAs (Fintype {W : Finset (Fin 3) //
    W ∈ (univ : Finset (Finset (Fin 3))).filter fun W => W.card ≤ 1})

instance : Nonempty oneWinner := ⟨⟨∅, by simp [oneWinner]⟩⟩

theorem exists_max_oneWinner (v : Fin 3 → Finset (Fin 3) → ℝ) :
    ∃ a ∈ (univ : Finset oneWinner), ∀ b ∈ (univ : Finset oneWinner),
      VCG.welfare v (b : Finset (Fin 3)) ≤ VCG.welfare v (a : Finset (Fin 3)) :=
  exists_max_image univ (fun a : oneWinner => VCG.welfare v (a : Finset (Fin 3))) univ_nonempty

/-- The rule maximizing reported welfare over `oneWinner`. -/
noncomputable def oneWinnerRule (v : Fin 3 → Finset (Fin 3) → ℝ) : oneWinner :=
  Classical.choose (exists_max_oneWinner v)

theorem isMaximalInRange_oneWinnerRule : IsMaximalInRange oneWinner oneWinnerRule :=
  fun v a => (Classical.choose_spec (exists_max_oneWinner v)).2 a (mem_univ a)

/-- Every outcome of the range is feasible: at most one request is served. -/
theorem isFeasible_of_mem_oneWinner {W : Finset (Fin 3)} (hW : W ∈ oneWinner) :
    IsFeasible reqs W := by
  have hc : W.card ≤ 1 := by simpa [oneWinner] using hW
  intro i hi j hj hij
  exact absurd (card_le_one.1 hc i hi j hj) hij

/-- **Maximal in range with Groves payments is incentive compatible**, as an instance of the
canonical theorem, with range Clarke pivots. -/
theorem isIncentiveCompatible_oneWinnerRule :
    VCG.IsIncentiveCompatible (fun u => (oneWinnerRule u : Finset (Fin 3)))
      (VCG.grovesPayment (fun u => (oneWinnerRule u : Finset (Fin 3)))
        (rangeClarkePivot oneWinner)) :=
  isMaximalInRange_oneWinnerRule.isIncentiveCompatible (rangeClarkePivot_independent oneWinner)

/-- In particular the overbid to `6` does not help bidder `0` under the fixed-range rule. -/
example : smv bids 0 (oneWinnerRule (Function.update (smv bids) 0 overbid) : Finset (Fin 3)) -
      VCG.grovesPayment (fun u => (oneWinnerRule u : Finset (Fin 3))) (rangeClarkePivot oneWinner)
        (Function.update (smv bids) 0 overbid) 0 ≤
    smv bids 0 (oneWinnerRule (smv bids) : Finset (Fin 3)) -
      VCG.grovesPayment (fun u => (oneWinnerRule u : Finset (Fin 3))) (rangeClarkePivot oneWinner)
        (smv bids) 0 :=
  isIncentiveCompatible_oneWinnerRule 0 (smv bids) overbid

/-- The fixed-range rule attains welfare `8` on the truthful reports, the best single winner. -/
theorem welfare_oneWinnerRule :
    VCG.welfare (smv bids) (oneWinnerRule (smv bids) : Finset (Fin 3)) = 8 := by
  apply le_antisymm
  · have hW := (oneWinnerRule (smv bids)).2
    have hc : (oneWinnerRule (smv bids) : Finset (Fin 3)).card ≤ 1 := by
      simpa [oneWinner] using hW
    generalize (oneWinnerRule (smv bids) : Finset (Fin 3)) = W at hc ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · rw [card_eq_zero.mp h0]
      norm_num [VCG.welfare, smv]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      fin_cases i <;> norm_num [VCG.welfare, Fin.sum_univ_three, smv, bids, bidsOf]
  · have h := isMaximalInRange_oneWinnerRule (smv bids) ⟨{2}, by simp [oneWinner]⟩
    refine le_trans (le_of_eq ?_) h
    norm_num [VCG.welfare, Fin.sum_univ_three, smv, bids, bidsOf]

/-- Range Clarke payments are nonnegative, by the canonical theorem. -/
example (i : Fin 3) :
    0 ≤ VCG.grovesPayment (fun u => (oneWinnerRule u : Finset (Fin 3)))
      (rangeClarkePivot oneWinner) (smv bids) i :=
  rangeClarkePayment_nonneg oneWinnerRule (smv bids) i

-- Only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
#print axioms optWelfare_le_sqrt_two_mul
#print axioms mem_winners_iff
#print axioms not_isIncentiveCompatible_greedyRule
#print axioms not_isMaximalInRange_greedyRule
#print axioms isIncentiveCompatible_oneWinnerRule
#print axioms criticalPrice_zero
#print axioms criticalPrice_two
#print axioms losUtility_overbid_le
#print axioms welfare_oneWinnerRule

end CSLibExtTest.GameTheory.CombinatorialAuctionLOSExercises
