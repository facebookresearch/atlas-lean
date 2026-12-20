/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.AggregationIndeterminacy
public import MathlibExtTest.GameTheory.SocialChoice.StrongSimpleGames
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Tests for information aggregation and social indeterminacy

Kalai's theorem applies to every sequence of strong simple games that aggregates information,
and gives the cyclic tournament on three alternatives as a social preference for all large
indices. A constant sequence of dictator games does not lead to complete social indeterminacy, so
by the theorem it does not aggregate information. The theorem needs the games strong: in the
simple game on `k + 1` voters in which every nonempty coalition wins, `P_p = 1 - (1 - p) ^ (k + 1)`
tends to `1` for every `p > 1/2`, but the cyclic tournament is never a social preference, as it
would need all voters to agree on each pair.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.AggregationIndeterminacy

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy
open MathlibExtTest.GameTheory.SocialChoice.StrongSimpleGames
open unitInterval Filter Topology

/-! ### The theorem -/

example {N : ℕ → Type*} [∀ k, Finite (N k)] (v : ∀ k, CoopGame (N k))
    (hsimple : ∀ k, IsSimple (v k)) (hstrong : ∀ k, IsStrong (v k))
    (hagg : HasAsymptoticallyCompleteAggregation v) : LeadsToCompleteSocialIndeterminacy v :=
  leadsToCompleteSocialIndeterminacy_of_hasAsymptoticallyCompleteAggregation v hsimple hstrong hagg

/-- For all large indices, some profile has the cyclic tournament on three alternatives as its
social preference. -/
example {N : ℕ → Type*} [∀ k, Finite (N k)] (v : ∀ k, CoopGame (N k))
    (hsimple : ∀ k, IsSimple (v k)) (hstrong : ∀ k, IsStrong (v k))
    (hagg : HasAsymptoticallyCompleteAggregation v) :
    ∃ k₀, ∀ k ≥ k₀, ∃ R : Profile (Fin 3) (N k), socialPreference (v k) R = cycle3 :=
  leadsToCompleteSocialIndeterminacy_of_hasAsymptoticallyCompleteAggregation v hsimple hstrong hagg
    (Fin 3) cycle3 isTournament_cycle3

/-! ### Dictator games -/

/-- A constant sequence of dictator games does not aggregate information: by the theorem, it
would lead to complete social indeterminacy. -/
theorem not_hasAsymptoticallyCompleteAggregation_dictator {N : Type*} [Finite N] (d : N) :
    ¬ HasAsymptoticallyCompleteAggregation (fun _ : ℕ => dictator d) := fun h =>
  not_leadsToCompleteSocialIndeterminacy_dictator d
    (leadsToCompleteSocialIndeterminacy_of_hasAsymptoticallyCompleteAggregation _
      (fun _ => isSimple_dictator d) (fun _ => isStrong_dictator d) h)

/-! ### The games need to be strong -/

open Classical in
/-- The simple game on `k + 1` voters in which every nonempty coalition wins. -/
noncomputable def anyone (k : ℕ) : CoopGame (Fin (k + 1)) :=
  ⟨fun S => if S.Nonempty then 1 else 0, by simp⟩

theorem isSimple_anyone (k : ℕ) : IsSimple (anyone k) := by
  refine ⟨fun S => ?_, by simp [anyone]⟩
  by_cases h : S.Nonempty <;> simp [anyone, h]

/-- The game is not strong: a voter and the others both win. -/
theorem not_isStrong_anyone (k : ℕ) : ¬ IsStrong (anyone (k + 1)) := by
  intro h
  have h1 := h {0}
  have hne : ({0}ᶜ : Set (Fin (k + 2))).Nonempty := ⟨1, by simp⟩
  simp [anyone, hne] at h1

/-- `P_p` of the game in which every nonempty coalition wins, by `winProb_eq_sum`. -/
theorem winProb_anyone (k : ℕ) (p : I) :
    winProb (anyone k) p = 1 - (1 - (p : ℝ)) ^ (k + 1) := by
  rw [winProb_eq_sum _ (isSimple_anyone k).zeroOne]
  have hv : ∀ S : Finset (Fin (k + 1)), (anyone k).charFun S = 1 - if S = ∅ then 1 else 0 := by
    intro S
    by_cases h : S = ∅
    · subst h
      simp [anyone]
    · have : (S : Set (Fin (k + 1))).Nonempty := by
        simpa [Finset.coe_nonempty] using Finset.nonempty_iff_ne_empty.mpr h
      simp [anyone, this, h]
  simp only [hv, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.card_empty, pow_zero, one_mul,
    Fintype.card_fin, Nat.sub_zero]
  have hbin := Finset.sum_pow_mul_eq_add_pow (p : ℝ) (1 - p : ℝ)
    (Finset.univ : Finset (Fin (k + 1)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hbin
  rw [hbin]
  ring

/-- The games in which every nonempty coalition wins aggregate information. -/
theorem hasAsymptoticallyCompleteAggregation_anyone :
    HasAsymptoticallyCompleteAggregation anyone := by
  intro p hp
  simp only [winProb_anyone]
  have h0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  have h1 : 1 - (p : ℝ) < 1 := by linarith
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.sub this

/-- The cyclic tournament is never a social preference of these games: each of its pairs would
need every voter to prefer it, and a voter's order is transitive. -/
theorem cycle3_notMem_socialWelfareImage_anyone (k : ℕ) :
    cycle3 ∉ socialWelfareImage (anyone k) (Fin 3) := by
  rintro ⟨R, hR⟩
  -- no voter prefers `b` to `a` when the tournament prefers `a` to `b`
  have hall : ∀ a b : Fin 3, cycle3 a b → (R 0).lt a b := by
    intro a b hab
    have hne : a ≠ b := by
      rintro rfl
      exact isTournament_cycle3.1 a hab
    have hba : ¬ socialPreference (anyone k) R b a := by
      rw [hR]
      revert a b
      decide
    by_contra h
    apply hba
    have : ((R 0).lt b a) := ((R 0).total hne).resolve_left h
    have hS : ({i | (R i).lt b a} : Set (Fin (k + 1))).Nonempty := ⟨0, this⟩
    simp [socialPreference, IsWinning, anyone, hS]
  have h01 := hall 0 1 (by decide)
  have h12 := hall 1 2 (by decide)
  have h20 := hall 2 0 (by decide)
  exact (R 0).irrefl 0 ((R 0).trans ((R 0).trans h01 h12) h20)

/-- So these games, simple but not strong, aggregate information without leading to complete
social indeterminacy. -/
theorem not_leadsToCompleteSocialIndeterminacy_anyone :
    ¬ LeadsToCompleteSocialIndeterminacy anyone := by
  intro h
  obtain ⟨k₀, hk⟩ := h (Fin 3) cycle3 isTournament_cycle3
  exact cycle3_notMem_socialWelfareImage_anyone k₀ (hk k₀ le_rfl)

end MathlibExtTest.GameTheory.SocialChoice.AggregationIndeterminacy
