/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.CondorcetWinningSets
import Mathlib.Tactic.FinCases

/-! Examples and checks for `MathlibExt.GameTheory.SocialChoice.CondorcetWinningSets`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.CondorcetWinningSets

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle

/-- In the Condorcet cycle `condorcetProfile`, voter `i` prefers `a` to `b` exactly when `a` has
the smaller cyclic rank `crank i a`. -/
private theorem condorcetProfile_lt_iff (i a b : Fin 3) :
    (condorcetProfile i).lt a b ↔ crank i a < crank i b :=
  Iff.rfl

open Classical in
/-- In the three-voter Condorcet cycle `condorcetProfile`, where voter `i` ranks
`i ≻ i + 1 ≻ i + 2` (mod 3), exactly one voter ranks `2` above both `0` and `1`. -/
private theorem card_prefers_two : (Finset.univ.filter fun i : Fin 3 =>
    ∀ s ∈ ({0, 1} : Finset (Fin 3)), (condorcetProfile i).lt 2 s).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨2, ?_⟩
  ext i
  fin_cases i <;> simp [condorcetProfile_lt_iff, crank]

/-- In the Condorcet cycle `condorcetProfile`, the set `{0, 1}` is a Condorcet winning set. -/
example : IsCondorcetWinningSet condorcetProfile {0, 1} := by
  rw [isCondorcetWinningSet_def]
  intro a ha
  have ha2 : a = 2 := by
    fin_cases a <;> simp_all
  subst ha2
  convert (show 2 * 1 < Fintype.card (Fin 3) by simp) using 3
  convert card_prefers_two

/-- In the Condorcet cycle `condorcetProfile`, alternative `2` does not beat alternative `1` by a
strict majority. -/
private theorem not_majorityPrefers_two_one : ¬ MajorityPrefers condorcetProfile 2 1 := by
  have h : supporters condorcetProfile 2 1 = {2} := by
    ext i
    fin_cases i <;> simp [supporters, condorcetProfile_lt_iff, crank, Finset.mem_filter]
  unfold MajorityPrefers
  rw [h]
  simp

/-- In the Condorcet cycle `condorcetProfile`, no singleton is a Condorcet winning set. -/
example (a : Fin 3) : ¬ IsCondorcetWinningSet condorcetProfile {a} := by
  rw [isCondorcetWinningSet_singleton_iff condorcetProfile a inferInstance inferInstance
    inferInstance]
  intro h
  fin_cases a
  · exact condorcet_nmaj02 (h 2 (by decide))
  · exact condorcet_nmaj10 (h 0 (by decide))
  · exact not_majorityPrefers_two_one (h 1 (by decide))

/-- The Condorcet cycle `condorcetProfile` has Condorcet dimension `2`. -/
example : condorcetDimension condorcetProfile = 2 := by
  have hwin : IsCondorcetWinningSet condorcetProfile {0, 1} := by
    rw [isCondorcetWinningSet_def]
    intro a ha
    have ha2 : a = 2 := by
      fin_cases a <;> simp_all
    subst ha2
    convert (show 2 * 1 < Fintype.card (Fin 3) by simp) using 3
    convert card_prefers_two
  have hle : condorcetDimension condorcetProfile ≤ 2 := by
    simpa using condorcetDimension_le hwin
  have hne : condorcetDimension condorcetProfile ≠ 1 := by
    rw [Ne, condorcetDimension_eq_one_iff condorcetProfile inferInstance inferInstance
      inferInstance]
    rintro ⟨a, ha⟩
    fin_cases a
    · exact condorcet_nmaj02 (ha 2 (by decide))
    · exact condorcet_nmaj10 (ha 0 (by decide))
    · exact not_majorityPrefers_two_one (ha 1 (by decide))
  have hge := one_le_condorcetDimension condorcetProfile inferInstance
  omega

/-- For every alternative `a` of a finite type and every finite nonempty set of voters, some
profile has `a` as its Condorcet winner and has Condorcet dimension `1`. -/
example {Alt Voter : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Voter] [Nonempty Voter]
    (a : Alt) : ∃ Q : Profile Alt Voter, IsCondorcetWinner Q a ∧ condorcetDimension Q = 1 := by
  obtain ⟨Q, hQ⟩ := exists_isCondorcetWinner (Voter := Voter) a
  exact ⟨Q, hQ, (condorcetDimension_eq_one_iff Q inferInstance inferInstance ⟨a⟩).mpr ⟨a, hQ⟩⟩

end MathlibExtTest.GameTheory.SocialChoice.CondorcetWinningSets
