/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.UniqueTradingCycleCore
import MathlibExtTest.GameTheory.Matching.TradingCycleStrategyproof
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! In the three-agent market the strict core contains only the swap of `0` and `1`.
The cyclic rotation is a distinct allocation in the weak core. -/

namespace MathlibExtTest.GameTheory.Matching.UniqueTradingCycleCore
open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.Matching.HousingMarket

private abbrev swap01 := Equiv.swap (0 : Fin 3) 1

private theorem ttc_eq_swap : threeAgentMarket.ttcAllocation = swap01 := by
  apply Equiv.ext
  intro i
  obtain ⟨h0, h1, h2⟩ := ThreeAgent.ttcAllocation_values
  fin_cases i
  · exact h0.trans (by decide)
  · exact h1.trans (by decide)
  · exact h2.trans (by decide)

example : threeAgentMarket.strictCore = {swap01} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · intro hv
    exact (threeAgentMarket.eq_ttcAllocation_of_mem_strictCore hv).trans ttc_eq_swap
  · rintro rfl
    rw [← ttc_eq_swap]
    exact threeAgentMarket.ttcAllocation_mem_strictCore

example : swap01 ∈ threeAgentMarket.weakCore ∧ finRotate 3 ∈ threeAgentMarket.weakCore ∧
    finRotate 3 ≠ swap01 := by
  refine ⟨ttc_eq_swap ▸ threeAgentMarket.ttcAllocation_mem_weakCore,
    rotation_mem_weakCore_diff_strictCore.1, ?_⟩
  intro h
  apply rotation_mem_weakCore_diff_strictCore.2
  rw [h, ← ttc_eq_swap]
  exact threeAgentMarket.ttcAllocation_mem_strictCore

end MathlibExtTest.GameTheory.Matching.UniqueTradingCycleCore

/-! ## Competitive prices: forced ties, strict comparisons, free prices, and sharp tier counts -/

namespace CompetitiveHousingPricesTest

open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.Matching.HousingMarket
open Set

private abbrev M := threeAgentMarket
private def trade := Equiv.swap (0 : Fin 3) 1

-- Two traders exchange their endowments; only the third trader wants a house it did not get.
private theorem swap_budgets (p : Fin 3 → ℝ) :
    M.BudgetSupports trade p ↔ p 0 = p 1 ∧ p 2 < p 0 := by
  have prefs : ∀ i h, (M.pref i).lt h (trade i) ↔ i = 2 ∧ (h = 0 ∨ h = 1) := by decide
  rw [M.budgetSupports_iff]; constructor
  · rintro ⟨same, better⟩
    exact ⟨(same 0).symm, better 2 0 ((prefs 2 0).mpr ⟨rfl, Or.inl rfl⟩)⟩
  · rintro ⟨eq, lt⟩; constructor
    · intro i; fin_cases i
      · exact eq.symm
      · exact eq
      · rfl
    · intro i h pref; obtain ⟨rfl, rfl|rfl⟩ := (prefs i h).mp pref
      · exact lt
      · exact lt.trans_le eq.le

private theorem supported : ∃ p, M.BudgetSupports trade p := by
  let p : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 2
  exact ⟨p, (swap_budgets p).mpr (by norm_num [p])⟩

example : trade = M.ttcAllocation := (M.ttc_unique_competitive trade).2.2.2.mp supported

-- Houses 0 and 1 have to tie; 2 is strictly cheaper, not just different in a chosen witness.
example : M.PriceReach trade 0 1 ∧ M.PriceReach trade 1 0 ∧ ¬ M.PriceReach trade 0 2 := by
  have iff := M.forced_housing_price_iff supported
  refine ⟨(iff 0 1).mp (fun p h ↦ ((swap_budgets p).mp h).1.le),
    (iff 1 0).mp (fun p h ↦ ((swap_budgets p).mp h).1.symm.le), ?_⟩
  intro path; obtain ⟨p, h⟩ := supported
  exact ((swap_budgets p).mp h).2.not_ge ((iff 0 2).mpr path p h)

-- An allocation in the weak core need not pass the mixed-cycle test.
example : (finRotate 3) ∈ M.weakCore ∧ ∃ i j,
    (M.pref i).lt (M.endowment j) (finRotate 3 i) ∧ M.PriceReach (finRotate 3) j i := by
  refine ⟨rotation_mem_weakCore_diff_strictCore.1, ?_⟩
  by_contra! noCycle
  have ok := (M.competitive_iff_no_price_cycle (finRotate 3)).1.mpr noCycle
  obtain ⟨p, hp⟩ := ok
  exact rotation_mem_weakCore_diff_strictCore.2 ((M.ttc_unique_competitive _).2.2.1 p hp)

-- All agents rank the houses in the same strict order. Every price level is necessary,
-- for arbitrarily large markets; no explicit computation of the noncomputable TTC is used.
private def common (n : ℕ) : HousingMarket (Fin (n + 1)) (Fin (n + 1)) where
  endowment := Equiv.refl _
  pref _ := ⟨(· < ·), lt_irrefl, lt_trans, lt_or_gt_of_ne⟩

private theorem common_prices (n : ℕ) (p : Fin (n + 1) → ℝ) :
    (common n).BudgetSupports (Equiv.refl _) p ↔ StrictAnti p := by
  rw [(common n).budgetSupports_iff]; change ((∀ i, p i = p i) ∧ ∀ i j, j < i → p i < p j) ↔ _
  exact ⟨fun h _ _ lt ↦ h.2 _ _ lt, fun h ↦ ⟨fun _ ↦ rfl, fun _ _ lt ↦ h lt⟩⟩

example (n : ℕ) : (common n).ttcRounds = n + 1 := by
  let N := common n
  have supp : N.BudgetSupports (Equiv.refl _) (fun i ↦ -(i.val : ℝ)) :=
    (common_prices ..).mpr (fun i j h ↦ neg_lt_neg (Nat.cast_lt.mpr h))
  have equal := (N.ttc_unique_competitive (Equiv.refl _)).2.2.2.mp ⟨_, supp⟩
  have canon := (N.ttc_unique_competitive (Equiv.refl _)).2.1
  rw [← equal] at canon
  have inj : Function.Injective N.roundPrice := by
    intro i j eq; apply ((common_prices ..).mp canon).injective
    exact congrArg (fun v : ℕ ↦ (v : ℝ)) eq
  rw [← (N.minimum_competitive_price_levels supp).2.1, Set.ncard_range_of_injective inj,
    Nat.card_fin]

-- If everyone already owns a favorite, any prices work; an incomparable pair can also tie.
private def independent : HousingMarket Bool Bool where
  endowment := Equiv.refl _
  pref i := ⟨fun h k ↦ h = i ∧ k ≠ i, fun _ h ↦ h.2 h.1,
    fun h k ↦ (h.2 k.1).elim, by decide +revert⟩

example (i j : Bool) (ne : i ≠ j) :
    let x := Equiv.refl Bool
    (∃ p, independent.BudgetSupports x p ∧ p i = p j) ∧
    (∃ p, independent.BudgetSupports x p ∧ p i < p j) ∧
    (∃ p, independent.BudgetSupports x p ∧ p j < p i) := by
  intro x
  have all (p : Bool → ℝ) : independent.BudgetSupports x p := fun k ↦ ⟨le_rfl, fun _ _ h ↦ h.2 rfl⟩
  have no {a b : Bool} (ab : a ≠ b) : ¬ independent.PriceReach x a b := by
    let p (h : Bool) : ℝ := if h = a then 1 else 0
    intro path
    have le := (independent.forced_housing_price_iff ⟨_, all p⟩ a b).mpr path p (all p)
    change p a ≤ p b at le; norm_num [p, ab.symm] at le
  obtain ⟨lt, eq, gt⟩ :=
    independent.incomparable_price_choices ⟨_, all (fun _ ↦ 1)⟩ (no ne) (no ne.symm)
  exact ⟨eq, lt, gt⟩

-- The extra signed price vectors introduce no new allocations, price tiers or forced comparisons.
example {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)
    (x : A ≃ H) (p : H → ℝ) (hp : M.BudgetSupports x p) :
    ∃ t : ℝ, (∀ h, 0 < p h + t) ∧ M.BudgetSupports x (fun h ↦ p h + t) ∧
      (∀ i j, p i + t ≤ p j + t ↔ p i ≤ p j) := by
  let _ := Finite.of_equiv A M.endowment
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨lo, -, hlo⟩ := Set.exists_min_image (Set.univ : Set H) p (Set.toFinite _)
    ⟨M.endowment a, Set.mem_univ _⟩
  refine ⟨1 - p lo, fun h ↦ by linarith [hlo h (Set.mem_univ h)], ?_,
    fun _ _ ↦ add_le_add_iff_right _⟩
  exact fun i ↦ ⟨(add_le_add_iff_right _).mpr (hp i).1,
    fun h hle ↦ (hp i).2 h ((add_le_add_iff_right _).mp hle)⟩

end CompetitiveHousingPricesTest
