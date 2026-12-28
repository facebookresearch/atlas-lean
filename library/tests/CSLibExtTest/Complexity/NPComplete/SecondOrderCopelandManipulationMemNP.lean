/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationMemNP
import MathlibExt.GameTheory.Matching.StableMechanism

/-!
# SECOND-ORDER COPELAND MANIPULATION NP membership tests

The tests decide an instance whose distinguished candidate wins once the manipulator ranks it
first, and an instance where two sincere voters keep the distinguished candidate from winning;
they decode the second instance from an encoding that writes the distinguished candidate as a
noncanonical binary payload, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.SecondOrderCopelandManipulationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

-- Candidates `0` and `1`; one sincere voter ranks `0` first; `0` is distinguished.
private def yesInstance : SecondOrderCopelandManipulationInstance := ([0, 1], [[0, 1]], 0)

-- Candidates `0` and `2`; two sincere voters rank `0` first; `2` is distinguished.
private def noInstance : SecondOrderCopelandManipulationInstance := ([0, 2], [[0, 2], [0, 2]], 2)

-- An instance whose candidates are `u` and `v` has no other candidate.
private theorem two_cases {i : SecondOrderCopelandManipulationInstance} {u v : ℕ}
    (hi : i.1 = [u, v]) (c : Candidate i) (hu : u ∈ i.1) (hv : v ∈ i.1) :
    c = ⟨u, hu⟩ ∨ c = ⟨v, hv⟩ := by
  have h : c.1 ∈ [u, v] := hi ▸ c.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.imp Subtype.ext Subtype.ext

-- With two candidates `a` and `b`, the candidates satisfying a test that holds of `b` and not of
-- `a` form a set of one element.
private theorem card_filter_two {i : SecondOrderCopelandManipulationInstance}
    (R : Candidate i → Prop) [DecidablePred R] (a b : Candidate i)
    (hall : ∀ c : Candidate i, c = a ∨ c = b) (ha : ¬ R a) (hb : R b) :
    (Finset.univ.filter R).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨b, Finset.ext fun c => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hc
    rcases hall c with rfl | rfl
    · exact absurd hc ha
    · rfl
  · rintro rfl
    exact hb

/-! ### A yes-instance -/

/-- The order of the candidates by their names: main's `rankOrder` with the names as ranks. -/
private def byName (i : SecondOrderCopelandManipulationInstance) :
    MathlibExt.Order.StrictTotalOrder (Candidate i) :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder (fun a => a.1)
    (fun _ _ h => Subtype.ext h)

private def y₀ : Candidate yesInstance := ⟨0, by simp [yesInstance]⟩

private def y₁ : Candidate yesInstance := ⟨1, by simp [yesInstance]⟩

private theorem y_cases (c : Candidate yesInstance) : c = y₀ ∨ c = y₁ :=
  two_cases rfl c _ _

-- Under the profile of two voters who rank the candidates by name, a candidate beats another
-- exactly when its name is smaller.
private theorem majority_byName (a b : Candidate yesInstance) :
    MajorityPrefers (fun _ : Fin 2 => byName yesInstance) a b ↔ a.1 < b.1 := by
  classical
  have hlt : (byName yesInstance).lt a b ↔ a.1 < b.1 := Iff.rfl
  unfold MajorityPrefers supporters
  by_cases h : a.1 < b.1 <;> simp [hlt, h]

private theorem yesInstance_feasible : SecondOrderCopelandManipulationFeasible yesInstance := by
  classical
  refine ⟨by decide, fun _ => byName yesInstance, fun k a b => ?_, fun q hq => ?_⟩
  · have hget : yesInstance.2.1.get k = [0, 1] := by
      obtain ⟨_ | k, hk⟩ := k
      · rfl
      · simp [yesInstance] at hk
    rw [hget]
    change a.1 < b.1 ↔ _
    rcases y_cases a with rfl | rfl <;> rcases y_cases b with rfl | rfl <;> decide
  · have hq₁ : q = y₁ := by
      rcases y_cases q with rfl | rfl
      · exact absurd rfl hq
      · rfl
    subst hq₁
    left
    change copelandScore (fun _ : Fin 2 => byName yesInstance) y₁ <
      copelandScore (fun _ : Fin 2 => byName yesInstance) y₀
    rw [copelandScore_eq, copelandScore_eq]
    unfold MathlibExt.GameTheory.SocialChoice.copelandScore
    simp only [majority_byName]
    rw [(Finset.card_filter_eq_zero_iff (s := Finset.univ)
        (p := fun b : Candidate yesInstance => y₁.1 < b.1)).2 (fun c _ => by
        rcases y_cases c with rfl | rfl <;> decide),
      card_filter_two (fun b => b.1 < y₁.1) y₁ y₀ (fun c => (y_cases c).symm) (by decide)
        (by decide),
      card_filter_two (fun b => y₀.1 < b.1) y₀ y₁ y_cases (by decide) (by decide),
      (Finset.card_filter_eq_zero_iff (s := Finset.univ)
        (p := fun b : Candidate yesInstance => b.1 < y₀.1)).2 (fun c _ => by
        rcases y_cases c with rfl | rfl <;> decide)]
    omega

private theorem yesInstance_accepted :
    secondOrderCopelandManipulationDec (bitEncode yesInstance) = true := by
  classical
  simp only [secondOrderCopelandManipulationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, yesInstance_feasible⟩

/-! ### A no-instance -/

private def n₀ : Candidate noInstance := ⟨0, by simp [noInstance]⟩

private def n₂ : Candidate noInstance := ⟨2, by simp [noInstance]⟩

private theorem n_cases (c : Candidate noInstance) : c = n₀ ∨ c = n₂ :=
  two_cases rfl c _ _

private theorem noInstance_infeasible : ¬ SecondOrderCopelandManipulationFeasible noInstance := by
  classical
  rintro ⟨hp, P, hsinc, hwin⟩
  have hne : n₀ ≠ n₂ := fun h => absurd (congrArg Subtype.val h) (by decide)
  -- the two sincere voters rank `0` above `2`
  have hs (k : ℕ) (hk : k < 2) : (P ⟨k, by simp [noInstance]; omega⟩).lt n₀ n₂ := by
    have h := (hsinc ⟨k, by simpa [noInstance] using hk⟩ n₀ n₂).2 (by
      obtain _ | _ | k := k
      · exact (by decide : List.idxOf (0 : ℕ) [0, 2] < List.idxOf 2 [0, 2])
      · exact (by decide : List.idxOf (0 : ℕ) [0, 2] < List.idxOf 2 [0, 2])
      · omega)
    exact h
  have h₀₂ : 2 ≤ (supporters P n₀ n₂).card := by
    have hsub : ({⟨0, by simp [noInstance]⟩, ⟨1, by simp [noInstance]⟩} :
        Finset (Fin (noInstance.2.1.length + 1))) ⊆ supporters P n₀ n₂ := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · exact hs 0 (by decide)
      · exact hs 1 (by decide)
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdisj : Disjoint (supporters P n₀ n₂) (supporters P n₂ n₀) := by
    rw [Finset.disjoint_left]
    intro k h h'
    simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact (P k).irrefl _ ((P k).trans h h')
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (supporters P n₀ n₂ ∪ supporters P n₂ n₀)
  have h3 : Fintype.card (Fin (noInstance.2.1.length + 1)) = 3 := by simp [noInstance]
  have hmaj : MajorityPrefers P n₀ n₂ := by
    unfold MajorityPrefers
    omega
  have hnmaj : ¬ MajorityPrefers P n₂ n₀ := by
    unfold MajorityPrefers
    omega
  have hself (c : Candidate noInstance) : ¬ MajorityPrefers P c c := by
    unfold MajorityPrefers supporters
    rw [Finset.filter_false_of_mem fun k _ => (P k).irrefl c]
    simp
  have hp' : (⟨noInstance.2.2, hp⟩ : Candidate noInstance) = n₂ := rfl
  rw [hp'] at hwin
  have hw := hwin n₀ hne
  rw [copelandScore_eq, copelandScore_eq] at hw
  unfold MathlibExt.GameTheory.SocialChoice.copelandScore at hw
  rw [card_filter_two (fun b => MajorityPrefers P n₀ b) n₀ n₂ n_cases (hself n₀) hmaj,
    (Finset.card_filter_eq_zero_iff (s := Finset.univ)
      (p := fun b => MajorityPrefers P b n₀)).2 (fun c _ => by
      rcases n_cases c with rfl | rfl
      · exact hself _
      · exact hnmaj),
    (Finset.card_filter_eq_zero_iff (s := Finset.univ)
      (p := fun b => MajorityPrefers P n₂ b)).2 (fun c _ => by
      rcases n_cases c with rfl | rfl
      · exact hnmaj
      · exact hself _),
    card_filter_two (fun b => MajorityPrefers P b n₂) n₂ n₀ (fun c => (n_cases c).symm)
      (hself n₂) hmaj] at hw
  rcases hw with h | ⟨h, -⟩ <;> simp at h

private theorem noInstance_rejected :
    secondOrderCopelandManipulationDec (bitEncode noInstance) = false := by
  classical
  simp [secondOrderCopelandManipulationDec, noInstance_infeasible]

-- The same instance, with the distinguished candidate `2` written as the noncanonical binary
-- payload `[false]` (canonically `[false, true]`), decodes to the same instance and is rejected.
example : secondOrderCopelandManipulationDec
    (delimit (bitEncode noInstance.1) ++ (delimit (bitEncode noInstance.2.1) ++ [false])) =
      false := by
  have h : bitDecode (α := SecondOrderCopelandManipulationInstance)
      (delimit (bitEncode noInstance.1) ++ (delimit (bitEncode noInstance.2.1) ++ [false])) =
        some noInstance := by decide
  simpa [secondOrderCopelandManipulationDec, h] using noInstance_rejected

/-! ### The verifier of NP membership -/

-- Adapted from the last example of
-- `library/tests/CSLibExtTest/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
        R (bitEncode yesInstance, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode noInstance).length →
        R (bitEncode noInstance, w) = false := by
  obtain ⟨p, R, hR, h⟩ := secondOrderCopelandManipulation_mem_NP
  refine ⟨p, R, hR, (h _).mp yesInstance_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode noInstance, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [noInstance_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.SecondOrderCopelandManipulationMemNP
