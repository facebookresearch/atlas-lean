/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAllocation
import Mathlib.Tactic.Linarith

/-!
# The VCG mechanism for combinatorial auctions

Feed the reported bundle valuations `b`, as valuations `outcomeValuation b` of feasible
allocations, to the general VCG mechanism of `MathlibExt.GameTheory.MechanismDesign.VCG` with
winner determination `allocate` and Clarke pivot payments (Nisan 2007, Definitions 9.16 and
9.19). A bidder that changes its bundle report changes only its own valuation of allocations
(`outcomeValuation_update`), so the general VCG theorem gives truthfulness against every bundle
misreport.

## Main results

* `clarkePivot_eq_maxWelfare_others`: the Clarke pivot term of bidder `i` is the optimal welfare
  of the auction among the other bidders alone; `clarkePivot_eq_maxWelfare_update_zero` gives
  the same value as the optimum with `i`'s report replaced by zero.
* `allocate_truthful`: VCG for combinatorial auctions is incentive compatible against every
  bundle misreport (Nisan 2007, Theorem 9.17; Roughgarden 2013, Lecture 7, Theorem 2.1).
* `vcgPayment_nonneg`, `vcgPayment_le`, `vcg_utility_nonneg`, `vcg_utility_nonneg_of_nonneg`,
  `vcgPayment_eq_zero_of_bundle_eq_empty`: payments are nonnegative; a truthful bidder's utility
  is at least its value for the empty bundle, hence nonnegative when that value is nonnegative
  (in particular for nonnegative valuations, Nisan 2007, Lemma 9.20); a bidder that receives
  the empty bundle pays nothing.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Definitions 9.16 and 9.19, Theorem 9.17 and Lemma 9.20.
* T. Roughgarden, CS364A: Algorithmic Game Theory, Stanford University, Fall 2013, Lecture 7,
  §2, Theorem 2.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-- **Own-bundle update.** Changing bidder `i`'s bundle report to `w` changes only bidder `i`'s
valuation of allocations, to `A ↦ w (A.bundle i)`. -/
theorem outcomeValuation_update {ι M : Type*} [DecidableEq ι] (b : ι → Finset M → ℝ) (i : ι)
    (w : Finset M → ℝ) :
    outcomeValuation (Function.update b i w) =
      Function.update (outcomeValuation b) i fun A => w (A.bundle i) := by
  funext j A
  by_cases h : j = i
  · subst h
    simp [outcomeValuation]
  · simp [outcomeValuation, Function.update_of_ne h]

/-! ### Clarke pivot terms -/

/-- **Removing a bidder keeps the others' welfare.** -/
theorem othersWelfare_clear {ι M : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Finset M → ℝ)
    (i : ι) (A : Allocation ι M) :
    VCG.othersWelfare (outcomeValuation b) i (A.clear i) =
      VCG.othersWelfare (outcomeValuation b) i A := by
  unfold VCG.othersWelfare
  refine sum_congr rfl fun j hj => ?_
  simp [outcomeValuation, Allocation.clear_bundle_of_ne _ (ne_of_mem_erase hj)]

/-- The others' welfare as a sum over the subtype of the other bidders. -/
private theorem othersWelfare_eq_sum_subtype {ι A : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → A → ℝ) (i : ι) (a : A) : VCG.othersWelfare v i a = ∑ j : {j // j ≠ i}, v j a :=
  Finset.sum_subtype (univ.erase i) (fun j => by simp) fun j => v j a

/-- **The pivot is attained without the bidder.** Some feasible allocation that gives bidder `i`
the empty bundle attains the Clarke pivot term of `i`. -/
theorem exists_clarkePivot_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) :
    ∃ B : Allocation ι M, B.bundle i = ∅ ∧
      VCG.clarkePivot i (outcomeValuation b) = VCG.othersWelfare (outcomeValuation b) i B := by
  obtain ⟨B, -, hB⟩ :=
    exists_mem_eq_sup' univ_nonempty fun B => VCG.othersWelfare (outcomeValuation b) i B
  exact ⟨B.clear i, B.clear_bundle_self i, by rw [othersWelfare_clear]; exact hB⟩

/-- **The pivot is the optimum among the others.** The Clarke pivot term of bidder `i` is the
optimal welfare of the auction of the same items among the bidders other than `i`. -/
theorem clarkePivot_eq_maxWelfare_others {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) :
    VCG.clarkePivot i (outcomeValuation b) = maxWelfare fun j : {j // j ≠ i} => b j := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [othersWelfare_eq_sum_subtype]
    exact welfare_le_maxWelfare (fun j : {j // j ≠ i} => b j) (A.restrict i)
  · refine sup'_le _ _ fun C _ => ?_
    refine le_trans (le_of_eq ?_)
      (le_sup' (fun B => VCG.othersWelfare (outcomeValuation b) i B)
        (mem_univ (Allocation.extend i C)))
    rw [othersWelfare_eq_sum_subtype]
    refine sum_congr rfl fun j _ => ?_
    simp only [outcomeValuation, Allocation.extend_bundle_of_ne i C j.2]

/-- **The pivot is the optimum with the bidder's report zeroed.** -/
theorem clarkePivot_eq_maxWelfare_update_zero {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype M] (b : ι → Finset M → ℝ) (i : ι) :
    VCG.clarkePivot i (outcomeValuation b) = maxWelfare (Function.update b i 0) := by
  unfold VCG.clarkePivot maxWelfare
  congr 1
  funext A
  rw [← welfare_outcomeValuation, VCG.welfare_eq _ i, outcomeValuation_update,
    VCG.othersWelfare_update]
  simp

/-! ### The VCG mechanism -/

/-- **VCG payment.** The Clarke pivot payment of bidder `i` in the VCG mechanism with winner
determination `allocate`: the optimal welfare of the others without `i` minus the others'
welfare in the chosen allocation (Nisan 2007, Definition 9.19). -/
noncomputable def vcgPayment {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) : ℝ :=
  VCG.grovesPayment outcomeArgmax VCG.clarkePivot (outcomeValuation b) i

/-- For finite bidders and items, bidder `i` pays the maximum reported welfare attainable by
all other bidders without `i`, minus their total reported value for the bundles they receive
in `allocate b`. -/
theorem vcgPayment_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) :
    vcgPayment b i = (maxWelfare fun j : {j // j ≠ i} => b j) -
      ∑ j ∈ univ.erase i, b j ((allocate b).bundle j) := by
  rw [vcgPayment, VCG.grovesPayment, clarkePivot_eq_maxWelfare_others]
  rfl

/-- **Truthfulness of VCG for combinatorial auctions.** Whatever the other bidders report, a
bidder with true bundle valuation `b i` does not gain by reporting any other bundle valuation
`w` (Nisan 2007, Theorem 9.17; Roughgarden 2013, Lecture 7, Theorem 2.1). -/
theorem allocate_truthful {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) (w : Finset M → ℝ) :
    b i ((allocate (Function.update b i w)).bundle i) - vcgPayment (Function.update b i w) i ≤
      b i ((allocate b).bundle i) - vcgPayment b i := by
  have h := VCG.isIncentiveCompatible_clarke (welfare_le_outcomeArgmax (A := Allocation ι M))
    i (outcomeValuation b) fun A => w (A.bundle i)
  unfold allocate vcgPayment
  rw [outcomeValuation_update]
  exact h

/-- **No bidder is paid.** VCG payments are nonnegative (Nisan 2007, Lemma 9.20). -/
theorem vcgPayment_nonneg {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) : 0 ≤ vcgPayment b i :=
  VCG.clarkePayment_nonneg _ _ _

/-- **Utility at least the empty-bundle value.** A truthful bidder's VCG utility is at least its
value for the empty bundle; equivalently it pays at most its value gain over the empty bundle. -/
theorem vcgPayment_le {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) (i : ι) : vcgPayment b i ≤ b i ((allocate b).bundle i) - b i ∅ := by
  obtain ⟨B, hBi, hB⟩ := exists_clarkePivot_eq b i
  have hopt := welfare_le_outcomeArgmax (outcomeValuation b) B
  rw [VCG.welfare_eq _ i, VCG.welfare_eq _ i] at hopt
  have hBv : outcomeValuation b i B = b i ∅ := by simp [outcomeValuation, hBi]
  unfold vcgPayment VCG.grovesPayment
  change _ - _ ≤ outcomeValuation b i (outcomeArgmax (outcomeValuation b)) - b i ∅
  linarith

/-- **Individual rationality with a nonnegative outside option.** If bidder `i` values the empty
bundle nonnegatively, its VCG utility under truthful reporting is nonnegative. -/
theorem vcg_utility_nonneg {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (b : ι → Finset M → ℝ) {i : ι} (h : 0 ≤ b i ∅) :
    0 ≤ b i ((allocate b).bundle i) - vcgPayment b i := by
  linarith [vcgPayment_le b i]

/-- **Individual rationality for nonnegative valuations.** If all reported valuations are
nonnegative, every truthful bidder gets a nonnegative VCG utility (Nisan 2007, Lemma 9.20). -/
theorem vcg_utility_nonneg_of_nonneg {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    {b : ι → Finset M → ℝ} (hb : ∀ i S, 0 ≤ b i S) (i : ι) :
    0 ≤ b i ((allocate b).bundle i) - vcgPayment b i :=
  VCG.clarke_utility_nonneg (welfare_le_outcomeArgmax (outcomeValuation b)) (fun i _ => hb i _) i

/-- **A losing bidder pays nothing.** A bidder that receives the empty bundle has VCG payment
zero. -/
theorem vcgPayment_eq_zero_of_bundle_eq_empty {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype M] {b : ι → Finset M → ℝ} {i : ι} (h : (allocate b).bundle i = ∅) :
    vcgPayment b i = 0 := by
  have := vcgPayment_le b i
  rw [h, sub_self] at this
  exact le_antisymm this (vcgPayment_nonneg b i)

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
