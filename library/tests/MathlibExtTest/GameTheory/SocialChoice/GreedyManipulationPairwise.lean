/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.GreedyManipulationPairwise
import Mathlib.Tactic.FinCases

/-!
# Greedy manipulation under Copeland and maximin: computed examples

Three candidates `Fin 3`, target `0`, two fixed voters, scan order `[0, 1, 2]` unless stated.
Every profile here is a list profile: each ballot is `ballotOfRanking` of a complete list.
`listMargin`, `listCopeland` and `listMaximin` compute the landed `netPreference`,
`copelandScore` and `maximinScore` of a list profile, and `netPreference_listProfile`,
`copelandScore_listProfile` and `maximinScore_listProfile` prove the agreement for every list
profile. With them the frozen trial scores `copelandTrialScore` and `maximinTrialScore` are
rewritten into computable ones, and the checks are closed by `decide`.

* Success profile `1 ≻ 0 ≻ 2`, `2 ≻ 1 ≻ 0`: for both rules greedy rejects `1` in slot two,
  places `2`, then `1`, and returns `[0, 2, 1]`. All three candidates tie (Copeland `0`,
  maximin `-1`), so the target is a co-winner; no ballot makes it the unique winner.
* Failure profile `1 ≻ 0 ≻ 2`, `1 ≻ 2 ≻ 0`: greedy returns `none`, and no strict ballot makes the
  target a co-winner (candidate `1` beats both others whatever the manipulator casts).
* Both outcomes hold for all six scan orders. On both profiles both trial scores are BTT
  monotone, and the two sides of `greedyManipulation_copeland_iff` and
  `greedyManipulation_maximin_iff` agree.
* `maximinScore_eq_two_mul_inf'_card_supporters_sub` holds on both profiles for every ballot.
* The scan list must list every candidate: with the scan list `[0]`, greedy returns `[0]` on the
  failure profile, so both equivalences fail without `IsRanking enum`.
* Tie convention, one fixed voter `1 ≻ 0 ≻ 2` and the ballot `0 ≻ 2 ≻ 1`: the pairs `{0, 1}`
  and `{1, 2}` tie, and Copeland counts a tie as zero for both candidates.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.GreedyManipulationPairwise

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

/-! ### Complete lists on three candidates -/

/-- The six complete ballots on three candidates. -/
def rankings3 : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- Every complete ballot on `Fin 3` is one of the six. -/
theorem mem_rankings3 {r : List (Fin 3)} (hr : IsRanking r) : r ∈ rankings3 := by
  obtain ⟨hnd, hall⟩ := hr
  have hle : r.length ≤ 3 := by simpa using hnd.length_le_card
  have hge : 3 ≤ r.length := by
    have h1 : (Finset.univ : Finset (Fin 3)) ⊆ r.toFinset :=
      fun a _ => List.mem_toFinset.2 (hall a)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2.trans (List.toFinset_card_le r)
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hge
  · simp at hge
  · simp at hge
  · clear hle hge hall
    revert hnd
    revert a b c
    decide
  · simp at hle

/-- A complete list on `Fin 3`, checked by evaluation. -/
theorem isRanking_of_decide {l : List (Fin 3)} (h : l.Nodup ∧ ∀ a, a ∈ l := by decide) :
    IsRanking l :=
  h

/-- A BTT-monotonicity check over the six complete ballots proves `BTTMonotone`. -/
theorem bttMonotone_of_check {s : List (Fin 3) → Fin 3 → ℤ}
    (h : ∀ r ∈ rankings3, ∀ r' ∈ rankings3, ∀ a : Fin 3,
      (∀ b : Fin 3, r.idxOf a < r.idxOf b → r'.idxOf a < r'.idxOf b) → s r a ≤ s r' a) :
    BTTMonotone s :=
  fun r r' hr hr' a hsub => h r (mem_rankings3 hr) r' (mem_rankings3 hr') a hsub

/-- Membership in `winners`, unfolded. -/
theorem mem_winners_iff (s : Fin 3 → ℤ) (p : Fin 3) : p ∈ winners s ↔ ∀ a, s a ≤ s p := by
  classical
  unfold winners
  simp

/-- Every strict ballot on `Fin 3` is the ballot of one of the six complete lists. -/
theorem exists_mem_rankings3 (b : MathlibExt.Order.StrictTotalOrder (Fin 3)) :
    ∃ r : {l : List (Fin 3) // IsRanking l}, r.1 ∈ rankings3 ∧ ballotOfRanking r = b := by
  obtain ⟨r, hr⟩ := exists_ballotOfRanking_eq b
  exact ⟨r, mem_rankings3 r.2, hr⟩

/-! ### Computable scores of list profiles -/

/-- Net preference of `a` over `b` in a profile of complete lists. -/
def listMargin {V : Type} [Fintype V] (R : V → List (Fin 3)) (a b : Fin 3) : ℤ :=
  ∑ i, ((if (R i).idxOf a < (R i).idxOf b then 1 else 0) -
    (if (R i).idxOf b < (R i).idxOf a then 1 else 0))

/-- Number of voters ranking `a` above `b` in a profile of complete lists. -/
def listSupport {V : Type} [Fintype V] (R : V → List (Fin 3)) (a b : Fin 3) : ℕ :=
  ∑ i, if (R i).idxOf a < (R i).idxOf b then 1 else 0

/-- Copeland score in a profile of complete lists. -/
def listCopeland {V : Type} [Fintype V] (R : V → List (Fin 3)) (a : Fin 3) : ℤ :=
  ((Finset.univ.filter fun b => 0 < listMargin R a b).card : ℤ) -
    ((Finset.univ.filter fun b => 0 < listMargin R b a).card : ℤ)

/-- Maximin score in a profile of complete lists. -/
def listMaximin {V : Type} [Fintype V] (R : V → List (Fin 3)) (a : Fin 3) : ℤ :=
  ((Finset.univ.erase a).image (listMargin R a)).min'
    (Finset.univ_nontrivial.erase_nonempty.image _)

/-- The profile whose voter `i` casts the ballot of the complete list `R i`. -/
def listProfile {V : Type} (R : V → {l : List (Fin 3) // IsRanking l}) : Profile (Fin 3) V :=
  fun i => ballotOfRanking (R i)

theorem netPreference_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (a b : Fin 3) :
    netPreference (listProfile R) a b = listMargin (fun i => (R i).1) a b := by
  classical
  unfold netPreference listMargin
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> exact if_congr Iff.rfl rfl rfl

theorem card_supporters_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (a b : Fin 3) :
    (CondorcetCycle.supporters (listProfile R) a b).card = listSupport (fun i => (R i).1) a b := by
  classical
  unfold CondorcetCycle.supporters listSupport
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl

theorem copelandScore_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (a : Fin 3) :
    copelandScore (listProfile R) a = listCopeland (fun i => (R i).1) a := by
  classical
  unfold copelandScore listCopeland
  congr 2
  · congr 1
    exact Finset.filter_congr fun b _ => by
      rw [majorityPrefers_iff_netPreference_pos, netPreference_listProfile]
  · congr 1
    exact Finset.filter_congr fun b _ => by
      rw [majorityPrefers_iff_netPreference_pos, netPreference_listProfile]

theorem maximinScore_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (a : Fin 3) :
    maximinScore (listProfile R) a = listMaximin (fun i => (R i).1) a := by
  have h : netPreference (listProfile R) a = listMargin (fun i => (R i).1) a :=
    funext (netPreference_listProfile R a)
  unfold maximinScore listMaximin
  simp only [h]

/-- Adding a complete list to a list profile gives a list profile over `Option`. -/
theorem addBallot_listProfile {V : Type} (R : V → {l : List (Fin 3) // IsRanking l})
    (r : {l : List (Fin 3) // IsRanking l}) :
    addBallot (listProfile R) (ballotOfRanking r) = listProfile fun o => o.elim r R := by
  funext o
  cases o <;> rfl

/-- The lists of the profile `P` with the manipulator's list `r` added as voter `none`. -/
def addList {V : Type} (R : V → List (Fin 3)) (r : List (Fin 3)) : Option V → List (Fin 3) :=
  fun o => o.elim r R

theorem val_elim {V : Type} (R : V → {l : List (Fin 3) // IsRanking l})
    (r : {l : List (Fin 3) // IsRanking l}) :
    (fun o : Option V => (o.elim r R).1) = addList (fun i => (R i).1) r.1 := by
  funext o
  cases o <;> rfl

theorem copelandScore_addBallot {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (r : {l : List (Fin 3) // IsRanking l})
    (a : Fin 3) :
    copelandScore (addBallot (listProfile R) (ballotOfRanking r)) a =
      listCopeland (addList (fun i => (R i).1) r.1) a := by
  rw [addBallot_listProfile, copelandScore_listProfile, val_elim]

theorem maximinScore_addBallot {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (r : {l : List (Fin 3) // IsRanking l})
    (a : Fin 3) :
    maximinScore (addBallot (listProfile R) (ballotOfRanking r)) a =
      listMaximin (addList (fun i => (R i).1) r.1) a := by
  rw [addBallot_listProfile, maximinScore_listProfile, val_elim]

/-- Computable Copeland trial score of a list profile. -/
def copelandTrialL {V : Type} [Fintype V] (R : V → List (Fin 3)) (r : List (Fin 3))
    (a : Fin 3) : ℤ :=
  if r.Nodup ∧ ∀ c, c ∈ r then listCopeland (addList R r) a else 0

/-- Computable maximin trial score of a list profile. -/
def maximinTrialL {V : Type} [Fintype V] (R : V → List (Fin 3)) (r : List (Fin 3))
    (a : Fin 3) : ℤ :=
  if r.Nodup ∧ ∀ c, c ∈ r then listMaximin (addList R r) a else 0

theorem copelandTrialScore_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) :
    copelandTrialScore (listProfile R) = copelandTrialL fun i => (R i).1 := by
  funext r a
  unfold copelandTrialScore profileScoreTrialScore copelandTrialL
  by_cases h : IsRanking r
  · have h' : r.Nodup ∧ ∀ c, c ∈ r := h
    rw [dite_eq_left h, ite_eq_left h', copelandScore_addBallot]
  · have h' : ¬ (r.Nodup ∧ ∀ c, c ∈ r) := h
    rw [dite_eq_right h, ite_eq_right h']

theorem maximinTrialScore_listProfile {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) :
    maximinTrialScore (listProfile R) = maximinTrialL fun i => (R i).1 := by
  funext r a
  unfold maximinTrialScore profileScoreTrialScore maximinTrialL
  by_cases h : IsRanking r
  · have h' : r.Nodup ∧ ∀ c, c ∈ r := h
    rw [dite_eq_left h, ite_eq_left h', maximinScore_addBallot]
  · have h' : ¬ (r.Nodup ∧ ∀ c, c ∈ r) := h
    rw [dite_eq_right h, ite_eq_right h']

/-! ### The profiles -/

/-- Success profile: fixed ballots `1 ≻ 0 ≻ 2` and `2 ≻ 1 ≻ 0`. -/
def fixedS : Fin 2 → {l : List (Fin 3) // IsRanking l} :=
  ![⟨[1, 0, 2], isRanking_of_decide⟩, ⟨[2, 1, 0], isRanking_of_decide⟩]

/-- Failure profile: fixed ballots `1 ≻ 0 ≻ 2` and `1 ≻ 2 ≻ 0`. -/
def fixedF : Fin 2 → {l : List (Fin 3) // IsRanking l} :=
  ![⟨[1, 0, 2], isRanking_of_decide⟩, ⟨[1, 2, 0], isRanking_of_decide⟩]

/-- One fixed ballot `1 ≻ 0 ≻ 2`: an even electorate once the manipulator votes. -/
def fixedT : Fin 1 → {l : List (Fin 3) // IsRanking l} :=
  ![⟨[1, 0, 2], isRanking_of_decide⟩]

/-- The ballot `0 ≻ 2 ≻ 1` that greedy returns on the success profile. -/
def r021 : {l : List (Fin 3) // IsRanking l} := ⟨[0, 2, 1], isRanking_of_decide⟩

/-! ### Copeland -/

/-- Copeland, success: `1` fails slot two, `2` passes, then `1` passes the last slot. -/
theorem copeland_success :
    greedyManipulation [0, 1, 2] (0 : Fin 3) (copelandTrialScore (listProfile fixedS)) =
      some [0, 2, 1] := by
  rw [copelandTrialScore_listProfile]
  decide

/-- On the returned ballot all three candidates have landed Copeland score `0`. -/
theorem copeland_success_scores (a : Fin 3) :
    copelandScore (addBallot (listProfile fixedS) (ballotOfRanking r021)) a = 0 := by
  rw [copelandScore_addBallot]
  revert a
  decide

/-- The target is a co-winner of the landed Copeland rule on the returned ballot. -/
theorem copeland_success_winner :
    (0 : Fin 3) ∈
      winners (copelandScore (addBallot (listProfile fixedS) (ballotOfRanking r021))) := by
  rw [mem_winners_iff]
  intro a
  rw [copeland_success_scores, copeland_success_scores]

/-- No strict ballot makes the target the unique Copeland winner in the success profile. -/
theorem copeland_success_not_unique :
    ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3), ∀ a : Fin 3, a ≠ 0 →
      copelandScore (addBallot (listProfile fixedS) b) a <
        copelandScore (addBallot (listProfile fixedS) b) 0 := by
  rintro ⟨b, hb⟩
  obtain ⟨r, hmem, rfl⟩ := exists_mem_rankings3 b
  simp only [copelandScore_addBallot] at hb
  have key : ∀ l ∈ rankings3, ¬ ∀ a : Fin 3, a ≠ 0 →
      listCopeland (addList (fun i => (fixedS i).1) l) a <
        listCopeland (addList (fun i => (fixedS i).1) l) 0 := by
    decide
  exact key r.1 hmem hb

/-- Copeland, failure: greedy returns `none`. -/
theorem copeland_failure :
    greedyManipulation [0, 1, 2] (0 : Fin 3) (copelandTrialScore (listProfile fixedF)) =
      none := by
  rw [copelandTrialScore_listProfile]
  decide

/-- No strict ballot makes the target a Copeland co-winner in the failure profile. -/
theorem copeland_failure_no_ballot :
    ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
      (0 : Fin 3) ∈ winners (copelandScore (addBallot (listProfile fixedF) b)) := by
  rintro ⟨b, hb⟩
  obtain ⟨r, hmem, rfl⟩ := exists_mem_rankings3 b
  rw [mem_winners_iff] at hb
  simp only [copelandScore_addBallot] at hb
  have key : ∀ l ∈ rankings3, ¬ ∀ a : Fin 3,
      listCopeland (addList (fun i => (fixedF i).1) l) a ≤
        listCopeland (addList (fun i => (fixedF i).1) l) 0 := by
    decide
  exact key r.1 hmem hb

/-- Both outcomes hold for every scan order. -/
theorem copeland_every_scan_order :
    (∀ e ∈ rankings3,
      (greedyManipulation e (0 : Fin 3) (copelandTrialScore (listProfile fixedS))).isSome) ∧
    (∀ e ∈ rankings3,
      greedyManipulation e (0 : Fin 3) (copelandTrialScore (listProfile fixedF)) = none) := by
  rw [copelandTrialScore_listProfile, copelandTrialScore_listProfile]
  decide

/-- The Copeland trial score is BTT monotone on the success profile. -/
theorem copeland_bttMonotone_success : BTTMonotone (copelandTrialScore (listProfile fixedS)) := by
  rw [copelandTrialScore_listProfile]
  exact bttMonotone_of_check (by decide)

/-- The Copeland trial score is BTT monotone on the failure profile. -/
theorem copeland_bttMonotone_failure : BTTMonotone (copelandTrialScore (listProfile fixedF)) := by
  rw [copelandTrialScore_listProfile]
  exact bttMonotone_of_check (by decide)

/-- Both sides of `greedyManipulation_copeland_iff` hold on the success profile. -/
theorem copeland_iff_sides_success :
    (greedyManipulation [0, 1, 2] (0 : Fin 3)
        (copelandTrialScore (listProfile fixedS))).isSome = true ∧
      ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (copelandScore (addBallot (listProfile fixedS) b)) :=
  ⟨by rw [copeland_success]; rfl, ⟨_, copeland_success_winner⟩⟩

/-- Neither side of `greedyManipulation_copeland_iff` holds on the failure profile. -/
theorem copeland_iff_sides_failure :
    (greedyManipulation [0, 1, 2] (0 : Fin 3)
        (copelandTrialScore (listProfile fixedF))).isSome = false ∧
      ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (copelandScore (addBallot (listProfile fixedF) b)) :=
  ⟨by rw [copeland_failure]; rfl, copeland_failure_no_ballot⟩

/-- Tie convention: with one fixed ballot `1 ≻ 0 ≻ 2` and the ballot `0 ≻ 2 ≻ 1`, the pairs
`{0, 1}` and `{1, 2}` tie, so `1` scores `0`; `0` beats `2`, so `0` scores `1` and `2` scores
`-1`. -/
theorem copeland_ties_count_zero :
    ¬ CondorcetCycle.MajorityPrefers (addBallot (listProfile fixedT) (ballotOfRanking r021)) 0 1 ∧
    ¬ CondorcetCycle.MajorityPrefers (addBallot (listProfile fixedT) (ballotOfRanking r021)) 1 0 ∧
    copelandScore (addBallot (listProfile fixedT) (ballotOfRanking r021)) 0 = 1 ∧
    copelandScore (addBallot (listProfile fixedT) (ballotOfRanking r021)) 1 = 0 ∧
    copelandScore (addBallot (listProfile fixedT) (ballotOfRanking r021)) 2 = -1 := by
  simp only [copelandScore_addBallot]
  simp only [majorityPrefers_iff_netPreference_pos, addBallot_listProfile,
    netPreference_listProfile, val_elim]
  decide

/-! ### Maximin -/

/-- Maximin, success: the same run as for Copeland. -/
theorem maximin_success :
    greedyManipulation [0, 1, 2] (0 : Fin 3) (maximinTrialScore (listProfile fixedS)) =
      some [0, 2, 1] := by
  rw [maximinTrialScore_listProfile]
  decide

/-- On the returned ballot all three candidates have landed maximin score `-1`. -/
theorem maximin_success_scores (a : Fin 3) :
    maximinScore (addBallot (listProfile fixedS) (ballotOfRanking r021)) a = -1 := by
  rw [maximinScore_addBallot]
  revert a
  decide

/-- The target is a co-winner of the landed maximin rule on the returned ballot. -/
theorem maximin_success_winner :
    (0 : Fin 3) ∈
      winners (maximinScore (addBallot (listProfile fixedS) (ballotOfRanking r021))) := by
  rw [mem_winners_iff]
  intro a
  rw [maximin_success_scores, maximin_success_scores]

/-- No strict ballot makes the target the unique maximin winner in the success profile. -/
theorem maximin_success_not_unique :
    ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3), ∀ a : Fin 3, a ≠ 0 →
      maximinScore (addBallot (listProfile fixedS) b) a <
        maximinScore (addBallot (listProfile fixedS) b) 0 := by
  rintro ⟨b, hb⟩
  obtain ⟨r, hmem, rfl⟩ := exists_mem_rankings3 b
  simp only [maximinScore_addBallot] at hb
  have key : ∀ l ∈ rankings3, ¬ ∀ a : Fin 3, a ≠ 0 →
      listMaximin (addList (fun i => (fixedS i).1) l) a <
        listMaximin (addList (fun i => (fixedS i).1) l) 0 := by
    decide
  exact key r.1 hmem hb

/-- Maximin, failure: greedy returns `none`. -/
theorem maximin_failure :
    greedyManipulation [0, 1, 2] (0 : Fin 3) (maximinTrialScore (listProfile fixedF)) =
      none := by
  rw [maximinTrialScore_listProfile]
  decide

/-- No strict ballot makes the target a maximin co-winner in the failure profile. -/
theorem maximin_failure_no_ballot :
    ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
      (0 : Fin 3) ∈ winners (maximinScore (addBallot (listProfile fixedF) b)) := by
  rintro ⟨b, hb⟩
  obtain ⟨r, hmem, rfl⟩ := exists_mem_rankings3 b
  rw [mem_winners_iff] at hb
  simp only [maximinScore_addBallot] at hb
  have key : ∀ l ∈ rankings3, ¬ ∀ a : Fin 3,
      listMaximin (addList (fun i => (fixedF i).1) l) a ≤
        listMaximin (addList (fun i => (fixedF i).1) l) 0 := by
    decide
  exact key r.1 hmem hb

/-- Both outcomes hold for every scan order. -/
theorem maximin_every_scan_order :
    (∀ e ∈ rankings3,
      (greedyManipulation e (0 : Fin 3) (maximinTrialScore (listProfile fixedS))).isSome) ∧
    (∀ e ∈ rankings3,
      greedyManipulation e (0 : Fin 3) (maximinTrialScore (listProfile fixedF)) = none) := by
  rw [maximinTrialScore_listProfile, maximinTrialScore_listProfile]
  decide

/-- The maximin trial score is BTT monotone on the success profile. -/
theorem maximin_bttMonotone_success : BTTMonotone (maximinTrialScore (listProfile fixedS)) := by
  rw [maximinTrialScore_listProfile]
  exact bttMonotone_of_check (by decide)

/-- The maximin trial score is BTT monotone on the failure profile. -/
theorem maximin_bttMonotone_failure : BTTMonotone (maximinTrialScore (listProfile fixedF)) := by
  rw [maximinTrialScore_listProfile]
  exact bttMonotone_of_check (by decide)

/-- Both sides of `greedyManipulation_maximin_iff` hold on the success profile. -/
theorem maximin_iff_sides_success :
    (greedyManipulation [0, 1, 2] (0 : Fin 3)
        (maximinTrialScore (listProfile fixedS))).isSome = true ∧
      ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (maximinScore (addBallot (listProfile fixedS) b)) :=
  ⟨by rw [maximin_success]; rfl, ⟨_, maximin_success_winner⟩⟩

/-- Neither side of `greedyManipulation_maximin_iff` holds on the failure profile. -/
theorem maximin_iff_sides_failure :
    (greedyManipulation [0, 1, 2] (0 : Fin 3)
        (maximinTrialScore (listProfile fixedF))).isSome = false ∧
      ¬ ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (maximinScore (addBallot (listProfile fixedF) b)) :=
  ⟨by rw [maximin_failure]; rfl, maximin_failure_no_ballot⟩

/-! ### The maximin source bridge on both profiles -/

/-- Least pairwise support of `a` in a profile of complete lists. -/
def listMinSupport {V : Type} [Fintype V] (R : V → List (Fin 3)) (a : Fin 3) : ℕ :=
  (Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty fun b => listSupport R a b

theorem inf'_card_supporters_addBallot {V : Type} [Fintype V]
    (R : V → {l : List (Fin 3) // IsRanking l}) (r : {l : List (Fin 3) // IsRanking l})
    (a : Fin 3) :
    (Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
        (fun b => (CondorcetCycle.supporters
          (addBallot (listProfile R) (ballotOfRanking r)) a b).card) =
      listMinSupport (addList (fun i => (R i).1) r.1) a := by
  unfold listMinSupport
  simp only [addBallot_listProfile, card_supporters_listProfile, val_elim]

/-- The statement of `maximinScore_eq_two_mul_inf'_card_supporters_sub`, checked for every
ballot added to the success and failure profiles. -/
theorem maximin_bridge_instances :
    ∀ R ∈ [fixedS, fixedF], ∀ r : {l : List (Fin 3) // IsRanking l}, ∀ a : Fin 3,
      maximinScore (addBallot (listProfile R) (ballotOfRanking r)) a =
        2 * (((Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
          fun b => (CondorcetCycle.supporters
            (addBallot (listProfile R) (ballotOfRanking r)) a b).card : ℕ) : ℤ) -
          Fintype.card (Option (Fin 2)) := by
  intro R hR r a
  rw [maximinScore_addBallot, inf'_card_supporters_addBallot]
  have key : ∀ R ∈ [fixedS, fixedF], ∀ l ∈ rankings3, ∀ a : Fin 3,
      listMaximin (addList (fun i => (R i).1) l) a =
        2 * (listMinSupport (addList (fun i => (R i).1) l) a : ℤ) -
          Fintype.card (Option (Fin 2)) := by
    decide
  exact key R hR r.1 (mem_rankings3 r.2) a

/-! ### The complete scan list is needed -/

/-- With the incomplete scan list `[0]`, greedy returns `[0]` on the failure profile although
no ballot works, so `greedyManipulation_copeland_iff` needs `IsRanking enum`. -/
theorem copeland_iff_needs_complete_enum :
    ¬ ((greedyManipulation [0] (0 : Fin 3)
        (copelandTrialScore (listProfile fixedF))).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (copelandScore (addBallot (listProfile fixedF) b))) := by
  intro h
  refine copeland_failure_no_ballot (h.1 ?_)
  rw [copelandTrialScore_listProfile]
  decide

/-- The same for maximin. -/
theorem maximin_iff_needs_complete_enum :
    ¬ ((greedyManipulation [0] (0 : Fin 3)
        (maximinTrialScore (listProfile fixedF))).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder (Fin 3),
        (0 : Fin 3) ∈ winners (maximinScore (addBallot (listProfile fixedF) b))) := by
  intro h
  refine maximin_failure_no_ballot (h.1 ?_)
  rw [maximinTrialScore_listProfile]
  decide

end MathlibExtTest.GameTheory.SocialChoice.GreedyManipulationPairwise
