/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.KemenyAgreement
public import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Tactic.FinCases

/-!
# Kemeny agreement and reinforcement: computed examples

Rankings of the three alternatives `0, 1, 2` (read `a, b, c`) are built with `rankOrder` from a
rank key, so `ranked x y` means `x` has the smaller key. The adjacent-swap counts are computed
from the defining filters (`kendallTau_rankOrder`, `pairAgreement_rankOrder`, then `decide`).
The singleton bound and the constant score for opposite ballots use the general theorems.

* One adjacent swap `abc` vs `bac`: one disagreement, two agreements, `1 + 2 = 3 = choose 3 2`.
* Reversal `abc` vs `cba`: three disagreements, no agreement.
* A ranking agrees with itself on `3` pairs: each unordered pair counts once, not `6` ordered
  pairs.
* No alternatives, one alternative, and no voters: every count is `0`, and with no voters every
  ranking is a Kemeny ranking.
* The cycle profile `abc, bca, cab`: `abc` has Kemeny score `4` and agreement `5`, out of
  `3 * choose 3 2 = 9`.
* Reinforcement with a common optimum: one ballot `abc` (unique optimum `abc`) and the two
  opposite ballots `abc, cba` (every ranking optimal) combine into `abc, abc, cba`, whose only
  Kemeny ranking is `abc`; the same for voter sets `{0}` and `{1, 2}` of three voters. The
  alternative `a` is the Condorcet winner of the combined profile and tops the common optimum.
* Opposite unanimous ballots without a common optimum: the optima `{abc}` and `{cba}` are
  disjoint, yet the combined profile `abc, cba` still has Kemeny rankings (all of them), so the
  common-optimum hypothesis of reinforcement cannot be dropped.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.SocialChoice.KemenyAgreement

open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.Matching.StableMechanism

/-- Kendall tau distance of key rankings, as a decidable count. -/
theorem kendallTau_rankOrder {n : ℕ} (f g : Fin n → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    kendallTau (rankOrder f hf) (rankOrder g hg) =
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : Fin n × Fin n => f p.1 < f p.2 ∧ g p.2 < g p.1).card := by
  unfold kendallTau
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rfl

/-- Pairwise agreement of key rankings, as a decidable count. -/
theorem pairAgreement_rankOrder {n : ℕ} (f g : Fin n → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    pairAgreement (rankOrder f hf) (rankOrder g hg) =
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : Fin n × Fin n => f p.1 < f p.2 ∧ g p.1 < g p.2).card := by
  unfold pairAgreement
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rfl

/-- `a ≻ b ≻ c`. -/
def abc : StrictTotalOrder (Fin 3) := rankOrder ![0, 1, 2] (by decide)
/-- `b ≻ a ≻ c`: `abc` with the top two swapped. -/
def bac : StrictTotalOrder (Fin 3) := rankOrder ![1, 0, 2] (by decide)
/-- `c ≻ b ≻ a`: the reversal of `abc`. -/
def cba : StrictTotalOrder (Fin 3) := rankOrder ![2, 1, 0] (by decide)
/-- `b ≻ c ≻ a`. -/
def bca : StrictTotalOrder (Fin 3) := rankOrder ![2, 0, 1] (by decide)
/-- `c ≻ a ≻ b`. -/
def cab : StrictTotalOrder (Fin 3) := rankOrder ![1, 2, 0] (by decide)

theorem choose_three_two : (Fintype.card (Fin 3)).choose 2 = 3 := by decide

/-! ### Week 5: agreement, complement and maximization -/

/-- One adjacent swap: one disagreement. -/
theorem kendallTau_abc_bac : kendallTau abc bac = 1 := by
  unfold abc bac
  rw [kendallTau_rankOrder]
  decide

/-- One adjacent swap: two agreements. -/
theorem pairAgreement_abc_bac : pairAgreement abc bac = 2 := by
  unfold abc bac
  rw [pairAgreement_rankOrder]
  decide

/-- The swap counts match the general complement `choose 3 2 = 3`. -/
example : kendallTau abc bac + pairAgreement abc bac = (Fintype.card (Fin 3)).choose 2 := by
  rw [kendallTau_abc_bac, pairAgreement_abc_bac, choose_three_two]

example : kendallTau abc bac + pairAgreement abc bac = 3 :=
  (kendallTau_add_pairAgreement abc bac).trans choose_three_two

/-- Reversal: three disagreements. -/
theorem kendallTau_abc_cba : kendallTau abc cba = 3 := by
  unfold abc cba
  rw [kendallTau_rankOrder]
  decide

/-- Reversal: no agreement. -/
theorem pairAgreement_abc_cba : pairAgreement abc cba = 0 := by
  unfold abc cba
  rw [pairAgreement_rankOrder]
  decide

/-- `cba` is the reversal of `abc`. -/
theorem cba_reverse : ∀ x y, cba.lt x y ↔ abc.lt y x := by
  unfold abc cba
  decide

/-- The reversal lemma reproduces the reversal count. -/
example : kendallTau cba abc = pairAgreement abc abc :=
  kendallTau_eq_pairAgreement_of_reverse cba_reverse abc

/-- Each unordered pair is counted once: a ranking agrees with itself on `3` pairs, while there
are `6` ordered pairs of distinct alternatives. -/
theorem pairAgreement_abc_abc : pairAgreement abc abc = 3 := by
  unfold abc
  rw [pairAgreement_rankOrder]
  decide

example : (Finset.univ : Finset (Fin 3)).offDiag.card = 6 := by decide

example : pairAgreement abc abc = (Fintype.card (Fin 3)).choose 2 := pairAgreement_self abc

/-- Full agreement identifies the ranking; the swap does not reach it. -/
example : pairAgreement abc bac ≠ (Fintype.card (Fin 3)).choose 2 := by
  rw [pairAgreement_abc_bac, choose_three_two]
  decide

theorem abc_ne_bac : abc ≠ bac := fun h => by
  have := pairAgreement_eq_choose_two_iff.mpr h
  rw [pairAgreement_abc_bac, choose_three_two] at this
  exact absurd this (by decide)

theorem abc_ne_cba : abc ≠ cba := fun h => by
  have := kendallTau_eq_zero_iff.mpr h
  rw [kendallTau_abc_cba] at this
  exact absurd this (by decide)

/-- No alternatives: no pairs, directly from the definition. -/
example (r s : StrictTotalOrder (Fin 0)) : pairAgreement r s = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p _ => p.1.elim0)

example (r s : StrictTotalOrder (Fin 0)) : kendallTau r s = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p _ => p.1.elim0)

example : (Fintype.card (Fin 0)).choose 2 = 0 := by decide

/-- One alternative: no pairs either, now from the general bound. -/
example (r s : StrictTotalOrder (Fin 1)) : pairAgreement r s = 0 := by
  have h := pairAgreement_le r s
  rw [Fintype.card_fin] at h
  exact Nat.le_zero.mp h

/-- The empty electorate. -/
def noVoters : Profile (Fin 3) (Fin 0) := fun i => i.elim0

example (r : StrictTotalOrder (Fin 3)) : kemenyScore noVoters r = 0 := by
  simp [kemenyScore]

example (r : StrictTotalOrder (Fin 3)) : kemenyAgreement noVoters r = 0 := by
  simp [kemenyAgreement]

example (r : StrictTotalOrder (Fin 3)) :
    kemenyScore noVoters r + kemenyAgreement noVoters r = 0 := by
  rw [kemenyScore_add_kemenyAgreement]
  simp

/-- With no voters every ranking is a Kemeny ranking. -/
example : kemenyRankings noVoters = Set.univ := by
  ext r
  simp only [Set.mem_univ, iff_true]
  intro s
  simp [kemenyScore]

/-- The cycle profile `abc, bca, cab`. -/
def cyc : Profile (Fin 3) (Fin 3) := ![abc, bca, cab]

theorem kemenyAgreement_cyc_abc : kemenyAgreement cyc abc = 5 := by
  have h1 : pairAgreement bca abc = 1 := by
    unfold bca abc
    rw [pairAgreement_rankOrder]
    decide
  have h2 : pairAgreement cab abc = 1 := by
    unfold cab abc
    rw [pairAgreement_rankOrder]
    decide
  change pairAgreement abc abc + (pairAgreement bca abc + (pairAgreement cab abc + 0)) = 5
  rw [pairAgreement_abc_abc, h1, h2]

theorem kemenyScore_cyc_abc : kemenyScore cyc abc = 4 := by
  have h1 : kendallTau bca abc = 2 := by
    unfold bca abc
    rw [kendallTau_rankOrder]
    decide
  have h2 : kendallTau cab abc = 2 := by
    unfold cab abc
    rw [kendallTau_rankOrder]
    decide
  change kendallTau abc abc + (kendallTau bca abc + (kendallTau cab abc + 0)) = 4
  rw [kendallTau_self, h1, h2]

/-- Score `4` and agreement `5` out of `3 * choose 3 2 = 9`. -/
example : kemenyScore cyc abc + kemenyAgreement cyc abc =
    Fintype.card (Fin 3) * (Fintype.card (Fin 3)).choose 2 := by
  rw [kemenyScore_cyc_abc, kemenyAgreement_cyc_abc]
  decide

/-! ### Week 6: reinforcement -/

/-- A profile whose Kemeny score is the distance to one ranking `b` has `b` as its only Kemeny
ranking. -/
theorem kemenyRankings_eq_singleton {V : Type*} [Fintype V] (P : Profile (Fin 3) V)
    (b : StrictTotalOrder (Fin 3)) (h : ∀ r, kemenyScore P r = kendallTau b r) :
    kemenyRankings P = {b} := by
  ext r
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hr
    have hle := hr b
    rw [h, h, kendallTau_self] at hle
    exact (kendallTau_eq_zero_iff.mp (Nat.le_zero.mp hle)).symm
  · rintro rfl s
    rw [h, h, kendallTau_self]
    exact Nat.zero_le _

/-- A profile whose Kemeny score is constant has every ranking as a Kemeny ranking. -/
theorem kemenyRankings_eq_univ {V : Type*} [Fintype V] (P : Profile (Fin 3) V) (c : ℕ)
    (h : ∀ r, kemenyScore P r = c) : kemenyRankings P = Set.univ := by
  ext r
  simp only [Set.mem_univ, iff_true]
  intro s
  rw [h, h]

/-- One ballot `abc`. -/
def onlyAbc : Profile (Fin 3) Unit := fun _ => abc
/-- One ballot `cba`. -/
def onlyCba : Profile (Fin 3) Unit := fun _ => cba
/-- The two opposite ballots `abc, cba`. -/
def opposite : Profile (Fin 3) (Fin 2) := ![abc, cba]

theorem kemenyRankings_onlyAbc : kemenyRankings onlyAbc = {abc} :=
  kemenyRankings_eq_singleton _ _ fun r => by simp [kemenyScore, onlyAbc]

theorem kemenyRankings_onlyCba : kemenyRankings onlyCba = {cba} :=
  kemenyRankings_eq_singleton _ _ fun r => by simp [kemenyScore, onlyCba]

theorem kemenyScore_opposite (r : StrictTotalOrder (Fin 3)) : kemenyScore opposite r = 3 := by
  change kendallTau abc r + (kendallTau cba r + 0) = 3
  rw [add_zero, kendallTau_add_kendallTau_of_reverse cba_reverse, choose_three_two]

theorem kemenyRankings_opposite : kemenyRankings opposite = Set.univ :=
  kemenyRankings_eq_univ _ 3 kemenyScore_opposite

/-- **Nonempty intersection.** `{abc} ∩ univ = {abc}`, so the combined profile `abc, abc, cba`
has `abc` as its only Kemeny ranking. -/
theorem kemenyRankings_onlyAbc_opposite :
    kemenyRankings (Sum.elim onlyAbc opposite) = {abc} := by
  rw [kemenyRankings_sumElim, kemenyRankings_onlyAbc, kemenyRankings_opposite,
    Set.inter_univ]
  rw [kemenyRankings_onlyAbc, kemenyRankings_opposite, Set.inter_univ]
  exact Set.singleton_nonempty abc

/-- Direct check of the combined scores: `abc` scores `3` and `bac` scores `4`. -/
example : kemenyScore (Sum.elim onlyAbc opposite) abc = 3 ∧
    kemenyScore (Sum.elim onlyAbc opposite) bac = 4 := by
  rw [kemenyScore_sumElim, kemenyScore_sumElim, kemenyScore_opposite, kemenyScore_opposite]
  have hb : kendallTau abc bac = 1 := kendallTau_abc_bac
  simp [kemenyScore, onlyAbc, kendallTau_self, hb]

/-- The same reinforcement for the voter sets `{0}` and `{1, 2}` of the profile `abc, abc, cba`
on three voters. -/
def threeVoters : Profile (Fin 3) (Fin 3) := ![abc, abc, cba]

theorem kemenyRankings_threeVoters :
    kemenyRankings (fun i : ↥(({0} : Finset (Fin 3)) ∪ {1, 2}) => threeVoters i) = {abc} := by
  have hS : kemenyRankings (fun i : ↥({0} : Finset (Fin 3)) => threeVoters i) = {abc} :=
    kemenyRankings_eq_singleton _ _ fun r => by
      unfold kemenyScore
      rw [Finset.sum_coe_sort ({0} : Finset (Fin 3)) (fun i => kendallTau (threeVoters i) r),
        Finset.sum_singleton]
      rfl
  have hT : kemenyRankings (fun i : ↥({1, 2} : Finset (Fin 3)) => threeVoters i) = Set.univ :=
    kemenyRankings_eq_univ _ 3 fun r => by
      unfold kemenyScore
      rw [Finset.sum_coe_sort ({1, 2} : Finset (Fin 3)) (fun i => kendallTau (threeVoters i) r),
        Finset.sum_pair (by decide)]
      change kendallTau abc r + kendallTau cba r = 3
      rw [kendallTau_add_kendallTau_of_reverse cba_reverse, choose_three_two]
  rw [kemenyRankings_restrict_union _ (by decide), hS, hT, Set.inter_univ]
  rw [hS, hT, Set.inter_univ]
  exact Set.singleton_nonempty abc

/-- `a` is the Condorcet winner of `abc, abc, cba`. -/
theorem isCondorcetWinner_onlyAbc_opposite :
    IsCondorcetWinner (Sum.elim onlyAbc opposite) 0 := by
  intro b hb
  have hsupp : CondorcetCycle.supporters (Sum.elim onlyAbc opposite) 0 b =
      {Sum.inl (), Sum.inr 0} := by
    ext i
    simp only [CondorcetCycle.supporters, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rcases i with ⟨⟩ | i <;> fin_cases b <;> try fin_cases i
    all_goals simp_all [onlyAbc, opposite, abc, cba, rankOrder]
  unfold CondorcetCycle.MajorityPrefers
  rw [hsupp]
  decide

/-- The Condorcet winner tops the common optimum. -/
example (b : Fin 3) (hb : b ≠ 0) : abc.lt 0 b :=
  lt_of_mem_kemenyRankings_inter_of_isCondorcetWinner onlyAbc opposite
    isCondorcetWinner_onlyAbc_opposite
    (by rw [kemenyRankings_onlyAbc, kemenyRankings_opposite, Set.inter_univ]; rfl) b hb

/-- **Opposite unanimous ballots.** The optima `{abc}` and `{cba}` do not meet. -/
theorem kemenyRankings_onlyAbc_inter_onlyCba :
    kemenyRankings onlyAbc ∩ kemenyRankings onlyCba = ∅ := by
  rw [kemenyRankings_onlyAbc, kemenyRankings_onlyCba]
  ext r
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro rfl
  exact abc_ne_cba

/-- The combined profile `abc, cba` still has Kemeny rankings: all of them. -/
theorem kemenyRankings_onlyAbc_onlyCba :
    kemenyRankings (Sum.elim onlyAbc onlyCba) = Set.univ :=
  kemenyRankings_eq_univ _ 3 fun r => by
    rw [kemenyScore_sumElim]
    simp only [kemenyScore, onlyAbc, onlyCba, Finset.univ_unique, Finset.sum_singleton]
    rw [kendallTau_add_kendallTau_of_reverse cba_reverse, choose_three_two]

/-- Without a common optimum the reinforcement equality fails. -/
example : kemenyRankings (Sum.elim onlyAbc onlyCba) ≠
    kemenyRankings onlyAbc ∩ kemenyRankings onlyCba := by
  rw [kemenyRankings_onlyAbc_onlyCba, kemenyRankings_onlyAbc_inter_onlyCba]
  exact Set.Nonempty.ne_empty ⟨abc, Set.mem_univ abc⟩

/-- Agreement form: `abc` maximizes the agreement score of the one-ballot profile. -/
example : ∀ s, kemenyAgreement onlyAbc s ≤ kemenyAgreement onlyAbc abc := by
  have h : abc ∈ kemenyRankings onlyAbc := by
    rw [kemenyRankings_onlyAbc]
    rfl
  exact (isKemenyRanking_iff_forall_kemenyAgreement_le onlyAbc abc).mp h

end MathlibExtTest.GameTheory.SocialChoice.KemenyAgreement
