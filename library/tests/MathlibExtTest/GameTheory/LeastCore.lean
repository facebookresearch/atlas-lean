/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LeastCore
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Tests for the least core

The two boundary checks of the least-core linear program: in the three-player majority game,
where a coalition is worth `1` when it has at least two players, the least-core value is `1/3`,
so the core is empty; in the two-player game worth `1` only to the grand coalition, it is
`-1/2`, so the core is nonempty, and restricting the slack to nonnegative numbers would change
the optimum.
-/

namespace MathlibExt.GameTheory.LeastCoreTests

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.Nucleolus
  MathlibExt.GameTheory.LeastCoreWanted MathlibExt.GameTheory.BondarevaShapleyWanted

/-- The three-player majority game: a coalition is worth `1` when it has at least two players. -/
noncomputable def majority : CoopGame (Fin 3) where
  charFun S := if 2 ≤ S.ncard then 1 else 0
  empty := by simp

theorem two_le_card : 2 ≤ Fintype.card (Fin 3) := by decide

/-- In the majority game, the equal split meets every proper nonempty coalition's constraint
with slack `1/3`. -/
theorem majority_equal_split (S : Finset (Fin 3)) (hS : S ∈ properCoalitions) :
    majority.charFun (S : Set (Fin 3)) ≤ ∑ _i ∈ S, (1 / 3 : ℝ) + 1 / 3 := by
  have hne := ((mem_properCoalitions S).mp hS).1
  have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
  simp only [majority, Set.ncard_coe_finset, sum_const, nsmul_eq_mul]
  split_ifs with h
  · have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
    linarith
  · linarith

/-- In the majority game, every feasible slack is at least `1/3`: the three two-player
constraints add up to `2 + 3t ≥ 3`. -/
theorem majority_slack_ge (x : Fin 3 → ℝ) (t : ℝ) (hx : ∑ i, x i = majority.charFun Set.univ)
    (h : ∀ S ∈ properCoalitions, majority.charFun (S : Set (Fin 3)) ≤ ∑ i ∈ S, x i + t) :
    1 / 3 ≤ t := by
  have hN : majority.charFun Set.univ = 1 := by simp [majority, Set.ncard_univ]
  have hpair : ∀ a b : Fin 3, a ≠ b → ({a, b} : Finset (Fin 3)) ∈ properCoalitions →
      1 ≤ x a + x b + t := by
    intro a b hab hmem
    have := h {a, b} hmem
    rw [sum_pair hab] at this
    have hv : majority.charFun (({a, b} : Finset (Fin 3)) : Set (Fin 3)) = 1 := by
      simp only [majority, Set.ncard_coe_finset, card_pair hab, le_refl, ↓reduceIte]
    linarith
  have h01 := hpair 0 1 (by decide) (by decide)
  have h02 := hpair 0 2 (by decide) (by decide)
  have h12 := hpair 1 2 (by decide) (by decide)
  rw [Fin.sum_univ_three, hN] at hx
  linarith

/-- The least-core value of the majority game is `1/3`. -/
theorem isLeast_majority :
    IsLeast (largestExcess majority two_le_card '' preimputations majority) (1 / 3) := by
  obtain ⟨⟨x, hx, hmin⟩, -⟩ := exists_isMinOn_largestExcess majority two_le_card
  have hleast : IsLeast (largestExcess majority two_le_card '' preimputations majority)
      (largestExcess majority two_le_card x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hLP := (leastCore_linearProgram majority two_le_card hleast).1
  have hthird : IsLeast {t | ∃ x : Fin 3 → ℝ, ∑ i, x i = majority.charFun Set.univ ∧
      ∀ S ∈ properCoalitions, majority.charFun (S : Set (Fin 3)) ≤ ∑ i ∈ S, x i + t}
      (1 / 3) := by
    refine ⟨⟨fun _ => 1 / 3, ?_, majority_equal_split⟩, ?_⟩
    · simp [majority, Set.ncard_univ]
    · rintro t ⟨x, hx, h⟩
      exact majority_slack_ge x t hx h
  rwa [hLP.unique hthird] at hleast

/-- The majority game has an empty core. -/
example : ¬ ∃ x, IsCoreAllocation majority x := by
  rw [(leastCore_linearProgram majority two_le_card isLeast_majority).2.2.2]
  norm_num

/-- The two-player game worth `1` only to the grand coalition. -/
noncomputable def unanimity : CoopGame (Fin 2) where
  charFun S := if S = Set.univ then 1 else 0
  empty := by simp [Set.empty_ne_univ]

theorem two_le_card_two : 2 ≤ Fintype.card (Fin 2) := by decide

/-- The least-core value of the two-player unanimity game is `-1/2`, attained by equal halves. -/
theorem isLeast_unanimity :
    IsLeast (largestExcess unanimity two_le_card_two '' preimputations unanimity) (-1 / 2) := by
  obtain ⟨⟨x, hx, hmin⟩, -⟩ := exists_isMinOn_largestExcess unanimity two_le_card_two
  have hleast : IsLeast (largestExcess unanimity two_le_card_two '' preimputations unanimity)
      (largestExcess unanimity two_le_card_two x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hLP := (leastCore_linearProgram unanimity two_le_card_two hleast).1
  have hN : unanimity.charFun Set.univ = 1 := by simp [unanimity]
  have hsing : ∀ S ∈ (properCoalitions : Finset (Finset (Fin 2))),
      unanimity.charFun (S : Set (Fin 2)) = 0 := by
    intro S hS
    have hSu := ((mem_properCoalitions S).mp hS).2
    have : (S : Set (Fin 2)) ≠ Set.univ := fun h => hSu (by exact_mod_cast h)
    simp [unanimity, this]
  have hhalf : IsLeast {t | ∃ x : Fin 2 → ℝ, ∑ i, x i = unanimity.charFun Set.univ ∧
      ∀ S ∈ properCoalitions, unanimity.charFun (S : Set (Fin 2)) ≤ ∑ i ∈ S, x i + t}
      (-1 / 2) := by
    refine ⟨⟨fun _ => 1 / 2, ?_, fun S hS => ?_⟩, ?_⟩
    · rw [hN, Fin.sum_univ_two]
      norm_num
    · rw [hsing S hS]
      have hS' := (mem_properCoalitions S).mp hS
      have hcard : S.card = 1 := by
        have h1 := hS'.1.card_pos
        have h2 : S.card < 2 := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hS'.2⟩)
          simpa using this
        omega
      rw [sum_const, hcard]
      norm_num
    · rintro t ⟨x, hx, h⟩
      have h0 := h {0} (by decide)
      have h1 := h {1} (by decide)
      rw [hsing _ (by decide), sum_singleton] at h0 h1
      rw [hN, Fin.sum_univ_two] at hx
      linarith
  rwa [hLP.unique hhalf] at hleast

/-- The two-player unanimity game has a nonempty core, as its least-core value is negative. -/
example : ∃ x, IsCoreAllocation unanimity x := by
  rw [(leastCore_linearProgram unanimity two_le_card_two isLeast_unanimity).2.2.2]
  norm_num

/-- With a nonnegative slack, the optimum of the unanimity game would be `0`, not `-1/2`:
the strong `0`-core is nonempty, but so is the strong `-1/2`-core. -/
example : (strongEpsilonCore unanimity (-1 / 2)).Nonempty := by
  rw [(leastCore_linearProgram unanimity two_le_card_two isLeast_unanimity).2.2.1]

/-- Every game on at least two players has a nonempty least core. -/
example {Player : Type*} [Fintype Player] [DecidableEq Player] (v : CoopGame Player)
    (hcard : 2 ≤ Fintype.card Player) : (leastCore v hcard).1.Nonempty :=
  (exists_isMinOn_largestExcess v hcard).2

/-- The equal split is an optimal payoff vector in the majority game. -/
example : (fun _ => 1 / 3) ∈ (leastCore majority two_le_card).1 := by
  obtain ⟨hmin, _, hopt, _, _⟩ := leastCore_linearProgram_csInf majority two_le_card
  rw [← hopt, hmin.unique isLeast_majority]
  exact ⟨by simp [majority, Set.ncard_univ], majority_equal_split⟩

/-- The strong `t`-core of the unanimity game is nonempty exactly for `t ≥ -1/2`. -/
example (t : ℝ) : (strongEpsilonCore unanimity t).Nonempty ↔ -1 / 2 ≤ t := by
  obtain ⟨hmin, _, _, hstrong, _⟩ := leastCore_linearProgram_csInf unanimity two_le_card_two
  rw [hstrong, hmin.unique isLeast_unanimity]

end MathlibExt.GameTheory.LeastCoreTests
