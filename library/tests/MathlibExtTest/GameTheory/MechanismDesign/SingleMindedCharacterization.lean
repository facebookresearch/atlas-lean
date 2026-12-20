/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleMindedCharacterization
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the characterization of truthful mechanisms for single-minded bidders

One bidder and two goods, `0` and `1`.

* Posting prices by request size, the bidder winning when its bid is at least the number of goods
  it requests and paying that number, is truthful by the characterization; so is the variant that
  sells only at bids strictly above that number, whose critical value is not a winning bid.
* Charging the winner its bid instead is not truthful: a winning bid of `2` for one good pays `2`,
  not the critical value `1`.
* Selling only both goods together, at price `0`, is not truthful: winning with both goods at the
  bid `0` but losing with one good at the bid `1` violates strict-value monotonicity.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleMindedCharacterization

open Function NNReal MathlibExt.GameTheory.MechanismDesign
  MathlibExt.GameTheory.MechanismDesign.SingleMinded

-- Reports for two goods.
private abbrev Rep := {S : Finset (Fin 2) // S.Nonempty} × ℝ≥0

private theorem update_apply_zero (r : Fin 1 → Rep) (i : Fin 1) (x : Rep) : update r i x 0 = x := by
  rw [Fin.fin_one_eq_zero i, update_self]

-- The bidder wins when `c` holds of its report.
private noncomputable def winIf (c : Rep → Prop) (r : Fin 1 → Rep) : Finset (Fin 1) := by
  classical exact if c (r 0) then {0} else ∅

private theorem mem_winIf (c : Rep → Prop) (r : Fin 1 → Rep) (i : Fin 1) :
    i ∈ winIf c r ↔ c (r 0) := by
  classical
  rw [Fin.fin_one_eq_zero i]
  unfold winIf
  split_ifs with h <;> simp [h]

-- The winner pays `f` of its report, a loser nothing.
private noncomputable def payIf (c : Rep → Prop) (f : Rep → ℝ) (r : Fin 1 → Rep) (i : Fin 1) :
    ℝ := by
  classical exact if i ∈ winIf c r then f (r 0) else 0

private theorem payIf_of_mem {c : Rep → Prop} {f : Rep → ℝ} {r : Fin 1 → Rep} {i : Fin 1}
    (h : i ∈ winIf c r) : payIf c f r i = f (r 0) := by
  simp [payIf, h]

private theorem payIf_of_notMem {c : Rep → Prop} {f : Rep → ℝ} {r : Fin 1 → Rep} {i : Fin 1}
    (h : i ∉ winIf c r) : payIf c f r i = 0 := by
  simp [payIf, h]

-- The utility of a truthful bidder.
private theorem reportUtility_truthful (c : Rep → Prop) (f : Rep → ℝ) (r : Fin 1 → Rep)
    (i : Fin 1) :
    reportUtility i (r i) (outcome (winIf c) (payIf c f) r) =
      (if i ∈ winIf c r then ((r 0).2 : ℝ) - f (r 0) else 0) := by
  have h := reportUtility_outcome_update (winIf c) (payIf c f) r i (r i) (r i)
  rw [update_eq_self] at h
  rw [h, Fin.fin_one_eq_zero i]
  by_cases hw : (0 : Fin 1) ∈ winIf c r
  · rw [ite_eq_left hw, ite_eq_left hw, payIf_of_mem hw, value_of_subset (Finset.Subset.refl _)]
  · rw [ite_eq_right hw, ite_eq_right hw, payIf_of_notMem hw]
    norm_num

-- The request size, as a real number.
private noncomputable def size (x : Rep) : ℝ := ((x.1 : Finset (Fin 2)).card : ℝ)

private theorem size_le_size {x y : Rep} (h : (y.1 : Finset (Fin 2)) ⊆ x.1) : size y ≤ size x :=
  Nat.cast_le.2 (Finset.card_le_card h)

/-! ### Posted prices -/

private def closed (x : Rep) : Prop := size x ≤ x.2

private theorem winSet_closed (r : Fin 1 → Rep) (i : Fin 1) (S : Finset (Fin 2))
    (hS : S.Nonempty) : winSet (winsAt (winIf closed) r i) S = Set.Ici (S.card : ℝ) := by
  ext b
  simp only [winSet, winsAt, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨_, _, _, h⟩
    rw [mem_winIf, update_apply_zero] at h
    exact h
  · intro h
    have hb : 0 ≤ b := le_trans (Nat.cast_nonneg _) h
    refine ⟨hb, hS, hb, ?_⟩
    rw [mem_winIf, update_apply_zero]
    exact h

-- Posting prices by request size is truthful.
example : IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := Fin 2) i)
    (outcome (winIf closed) (payIf closed size)) := by
  refine (isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical
    (winIf closed) (payIf closed size) (fun r i hi => payIf_of_notMem hi) (fun r i => ?_)
    (fun r i => ?_)).2 fun i r => ⟨?_, ?_⟩
  · unfold payIf
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · rw [reportUtility_truthful]
    split_ifs with h
    · rw [mem_winIf] at h
      exact sub_nonneg.2 h
    · exact le_rfl
  · intro x y hx hsub hlt
    rw [mem_winIf, update_apply_zero] at hx ⊢
    exact (size_le_size hsub).trans (hx.trans hlt.le)
  · intro x hx
    rw [payIf_of_mem hx, update_apply_zero, criticalPrice, CriticalBid.cutoff,
      winSet_closed r i _ x.1.2, csInf_Ici]
    rfl

private def opened (x : Rep) : Prop := size x < x.2

private theorem winSet_opened (r : Fin 1 → Rep) (i : Fin 1) (S : Finset (Fin 2))
    (hS : S.Nonempty) : winSet (winsAt (winIf opened) r i) S = Set.Ioi (S.card : ℝ) := by
  ext b
  simp only [winSet, winsAt, Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · rintro ⟨_, _, _, h⟩
    rw [mem_winIf, update_apply_zero] at h
    exact h
  · intro h
    have hb : 0 ≤ b := le_trans (Nat.cast_nonneg _) h.le
    refine ⟨hb, hS, hb, ?_⟩
    rw [mem_winIf, update_apply_zero]
    exact h

-- Selling only strictly above the price is truthful too: the critical value need not win.
example : IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := Fin 2) i)
    (outcome (winIf opened) (payIf opened size)) := by
  refine (isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical
    (winIf opened) (payIf opened size) (fun r i hi => payIf_of_notMem hi) (fun r i => ?_)
    (fun r i => ?_)).2 fun i r => ⟨?_, ?_⟩
  · unfold payIf
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · rw [reportUtility_truthful]
    split_ifs with h
    · rw [mem_winIf] at h
      exact sub_nonneg.2 h.le
    · exact le_rfl
  · intro x y hx hsub hlt
    rw [mem_winIf, update_apply_zero] at hx ⊢
    exact (size_le_size hsub).trans_lt (hx.trans hlt)
  · intro x hx
    rw [payIf_of_mem hx, update_apply_zero, criticalPrice, CriticalBid.cutoff,
      winSet_opened r i _ x.1.2, csInf_Ioi]
    rfl

/-! ### A first-price rule -/

-- The report of one good at the bid `2`.
private def oneGoodAtTwo : Rep := (⟨{0}, Finset.singleton_nonempty 0⟩, 2)

-- Charging the winner its bid is not truthful.
example : ¬ IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := Fin 2) i)
    (outcome (winIf closed) (payIf closed fun x => (x.2 : ℝ))) := by
  intro hD
  have hloss : ∀ r i, i ∉ winIf closed r → payIf closed (fun x => (x.2 : ℝ)) r i = 0 :=
    fun r i hi => payIf_of_notMem hi
  have hnonneg : ∀ r i, 0 ≤ payIf closed (fun x => (x.2 : ℝ)) r i := by
    intro r i
    unfold payIf
    split_ifs
    · exact (r 0).2.2
    · exact le_rfl
  have hIR : ∀ r i,
      0 ≤ reportUtility i (r i) (outcome (winIf closed) (payIf closed fun x => (x.2 : ℝ)) r) := by
    intro r i
    rw [reportUtility_truthful]
    split_ifs <;> simp
  have hx : (0 : Fin 1) ∈ winIf closed (update (fun _ => oneGoodAtTwo) 0 oneGoodAtTwo) := by
    rw [mem_winIf, update_apply_zero]
    show (({0} : Finset (Fin 2)).card : ℝ) ≤ 2
    norm_num
  have h := ((isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical
    (winIf closed) (payIf closed fun x => (x.2 : ℝ)) hloss hnonneg hIR).1 hD 0
    (fun _ => oneGoodAtTwo)).2 oneGoodAtTwo hx
  rw [payIf_of_mem hx, update_apply_zero, criticalPrice, CriticalBid.cutoff,
    winSet_closed _ 0 _ oneGoodAtTwo.1.2, csInf_Ici] at h
  have h2 : ((oneGoodAtTwo.2 : ℝ≥0) : ℝ) = 2 := rfl
  have h1 : ((oneGoodAtTwo.1 : Finset (Fin 2)).card : ℝ) = 1 := by
    show (({0} : Finset (Fin 2)).card : ℝ) = 1
    norm_num
  rw [h2, h1] at h
  norm_num at h

/-! ### Selling the bundle only -/

private def bundle (x : Rep) : Prop := (x.1 : Finset (Fin 2)) = Finset.univ

-- Both goods at the bid `0`, and one good at the bid `1`.
private def bothAtZero : Rep := (⟨Finset.univ, Finset.univ_nonempty⟩, 0)

private def oneAtOne : Rep := (⟨{0}, Finset.singleton_nonempty 0⟩, 1)

-- Selling only both goods together, for free, is not truthful.
example : ¬ IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := Fin 2) i)
    (outcome (winIf bundle) (payIf bundle fun _ => 0)) := by
  intro hD
  have hloss : ∀ r i, i ∉ winIf bundle r → payIf bundle (fun _ => (0 : ℝ)) r i = 0 :=
    fun r i hi => payIf_of_notMem hi
  have hnonneg : ∀ r i, 0 ≤ payIf bundle (fun _ => (0 : ℝ)) r i := by
    intro r i
    unfold payIf
    split_ifs <;> exact le_rfl
  have hIR : ∀ r i,
      0 ≤ reportUtility i (r i) (outcome (winIf bundle) (payIf bundle fun _ => 0) r) := by
    intro r i
    rw [reportUtility_truthful]
    split_ifs <;> simp
  have hx : (0 : Fin 1) ∈ winIf bundle (update (fun _ => bothAtZero) 0 bothAtZero) := by
    rw [mem_winIf, update_apply_zero]
    rfl
  have h := ((isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical
    (winIf bundle) (payIf bundle fun _ => 0) hloss hnonneg hIR).1 hD 0
    (fun _ => bothAtZero)).1 bothAtZero oneAtOne hx (Finset.subset_univ _) zero_lt_one
  rw [mem_winIf, update_apply_zero] at h
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  exact hne h

end MathlibExtTest.GameTheory.MechanismDesign.SingleMindedCharacterization
