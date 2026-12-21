/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
public import MathlibExt.GameTheory.SocialChoice.CondorcetConsistency
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Social choice course, weeks 1–4: worked exercises

Checked solutions of the exercises of weeks 1–4 of the course on social choice and rank
aggregation that are not already checked elsewhere, run against the library objects. The
alternatives are `A = 0`, `B = 1`, `C = 2`; ballots are the six labeled rankings `Label.order`
and the rank-vector bridges of `MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation`,
which rewrite each library score into a count the kernel evaluates.

* Exercise 1.1: the pair comparisons of `ABC`, transitivity forcing `A ≻ C`, and no ranking
  containing the cycle `A ≻ B ≻ C ≻ A` (`abc_pairs`, `eq_abc_of_lt`, `no_ranking_of_cycle`).
* Exercise 1.2: of the `2 ^ 3 = 8` orientations of the three pairs, exactly the `6` transitive
  ones are rankings; the other two are the two cycles (`card_orientation`,
  `card_transitive_orientation`, `not_transitive_orientations`, `range_toOrientation`,
  `toOrientation_injective`). Labeled profiles of three voters number `6 ^ 3 = 216`
  (`card_profile`); multisets of three ballots number `choose 8 3 = 56`
  (`card_ballot_multisets`), and every such multiset is the ballot multiset of a profile,
  invariant under relabeling the voters (`ballots_surjective`, `ballots_comp_perm`).
* Exercise 2.2: adding the voter `ACB` to the cycle gives the margins `2, 0, 0`, the majority
  relation with the single edge `A` beats `B`, and no Condorcet winner (`four_margins`,
  `four_majorityPrefers_iff`, `four_no_condorcetWinner`). The two-voter split `ABC`, `CBA` is
  `CyclicRankAggregation.split_zero_margin`.
* Exercise 3.1: on three `ABC` and two `BCA` voters the margins are `1, 1, 5`, Copeland gives
  `2, 0, -2` and elects `A`, plurality elects `A` and Borda (`bordaScore`) gives `6, 7, 2` and
  elects `B` (`five_margins`, `five_copeland`, `five_winners`).
* Exercise 3.2(a): `exists_score_winner` gives a winner on every nonempty finite set;
  `winners_fin_zero` shows what happens without alternatives. Exercise 3.2(b): no resolute rule is
  both anonymous
  and neutral at the Condorcet profile. The capstone's rotation `rot`, `relabel` and
  `relabel_rot_condorcetProfile` send the rotated profile to a relabeling of its voters, and
  `rot` fixes no alternative (`rot_ne`, `not_anonymous_and_neutral_at_cycle`); the resolute
  corollary of the capstone's set-valued `anonymous_neutral_cycle` is
  `no_anonymous_neutral_resolute_rule`.
* Exercise 4.1: in the five-voter profile `A` is the Condorcet winner, the maximin scores are
  `1, -1, -5`, maximin and Copeland elect `{A}` and Borda `{B}` (`five_isCondorcetWinner`,
  `five_maximin`, `five_winners`, `five_condorcet_not_borda`). Week 4 also notes that on the cycle
  maximin ties all three alternatives (`cycle_maximin`).
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.CourseWeeksOneToFour

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation

@[expose] public section

/-- Strict rankings of the three alternatives `A = 0`, `B = 1`, `C = 2`. -/
local notation "Ranking3" => MathlibExt.Order.StrictTotalOrder (Fin 3)

/-- The profile whose voter `i` casts the labeled ballot `b i`. -/
def ofLabels {V : Type*} (b : V → Label) : Profile (Fin 3) V :=
  ofRanks (fun i => (b i).rank) fun i => (b i).rank_injective

theorem ofLabels_lt {V : Type*} (b : V → Label) (i : V) (x y : Fin 3) :
    (ofLabels b i).lt x y ↔ (b i).rank x < (b i).rank y :=
  Iff.rfl

theorem ofLabels_apply {V : Type*} (b : V → Label) (i : V) : ofLabels b i = (b i).order :=
  rfl

/-! ## Exercise 1.1 -/

/-- The three pair comparisons of the ballot `ABC`. -/
theorem abc_pairs : Label.ABC.order.lt 0 1 ∧ Label.ABC.order.lt 1 2 ∧ Label.ABC.order.lt 0 2 := by
  simp only [Label.order_lt]
  decide

/-- `A ≻ B` and `B ≻ C` force `A ≻ C`, and with it the whole ballot `ABC`. -/
theorem eq_abc_of_lt (r : Ranking3) (h01 : r.lt 0 1) (h12 : r.lt 1 2) :
    r.lt 0 2 ∧ r = Label.ABC.order :=
  ⟨r.trans h01 h12, eq_order_of_lt r _ (by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | assumption | exact r.trans h01 h12)⟩

/-- `A ≻ B`, `B ≻ C` and `C ≻ A` are not the comparisons of any ranking. -/
theorem no_ranking_of_cycle : ¬ ∃ r : Ranking3, r.lt 0 1 ∧ r.lt 1 2 ∧ r.lt 2 0 :=
  fun ⟨r, h01, h12, h20⟩ => r.irrefl 0 (r.trans (r.trans h01 h12) h20)

/-! ## Exercise 1.2: orientations, profiles and multisets -/

/-- The three unordered pairs of `{A, B, C}`: pair `k` is `{pairFst k, pairSnd k}`. -/
def pairFst : Fin 3 → Fin 3 := ![0, 0, 1]

/-- Second members of the three pairs `{A, B}`, `{A, C}`, `{B, C}`. -/
def pairSnd : Fin 3 → Fin 3 := ![1, 2, 2]

/-- An orientation of the three pairs: `o k = true` puts `pairFst k` above `pairSnd k`. -/
abbrev Orientation := Fin 3 → Bool

/-- The comparison relation of an orientation. -/
def OrientLt (o : Orientation) (a b : Fin 3) : Prop :=
  ∃ k, (pairFst k = a ∧ pairSnd k = b ∧ o k = true) ∨ (pairFst k = b ∧ pairSnd k = a ∧ o k = false)

instance (o : Orientation) : DecidableRel (OrientLt o) := fun a b => by
  unfold OrientLt
  infer_instance

/-- An orientation is transitive when its comparisons are. -/
def IsTransitive (o : Orientation) : Prop :=
  ∀ a b c, OrientLt o a b → OrientLt o b c → OrientLt o a c

instance : DecidablePred IsTransitive := fun o => by
  unfold IsTransitive
  infer_instance

/-- Each orientation compares every pair of distinct alternatives exactly one way and no
alternative with itself. -/
theorem orientLt_tournament :
    ∀ (o : Orientation) (a b : Fin 3),
      ¬ OrientLt o a a ∧ (a ≠ b → (OrientLt o a b ↔ ¬ OrientLt o b a)) := by
  decide

/-- There are `2 ^ 3 = 8` orientations. -/
theorem card_orientation : Fintype.card Orientation = 8 := by
  decide

/-- Exactly `6` orientations are transitive. -/
theorem card_transitive_orientation : (Finset.univ.filter IsTransitive).card = 6 := by
  decide

/-- The cycle `A ≻ B`, `B ≻ C`, `C ≻ A`. -/
def cycleOrientation : Orientation := ![true, false, true]

/-- The reverse cycle `B ≻ A`, `C ≻ B`, `A ≻ C`. -/
def reverseCycleOrientation : Orientation := ![false, true, false]

/-- The two intransitive orientations are the two cycles. -/
theorem not_transitive_orientations :
    Finset.univ.filter (fun o => ¬ IsTransitive o) = {cycleOrientation, reverseCycleOrientation} ∧
      (OrientLt cycleOrientation 0 1 ∧ OrientLt cycleOrientation 1 2 ∧
        OrientLt cycleOrientation 2 0) ∧
      (OrientLt reverseCycleOrientation 1 0 ∧ OrientLt reverseCycleOrientation 2 1 ∧
        OrientLt reverseCycleOrientation 0 2) := by
  decide

open Classical in
/-- The orientation of the three pairs read off a ranking. -/
noncomputable def toOrientation (r : Ranking3) : Orientation :=
  fun k => decide (r.lt (pairFst k) (pairSnd k))

theorem toOrientation_order (l : Label) :
    toOrientation l.order = fun k => decide (l.rank (pairFst k) < l.rank (pairSnd k)) :=
  funext fun _ => decide_eq_decide.mpr (Label.order_lt l _ _)

/-- The orientation of a ranking has exactly the ranking's comparisons. -/
theorem orientLt_toOrientation (r : Ranking3) (a b : Fin 3) :
    OrientLt (toOrientation r) a b ↔ r.lt a b := by
  obtain ⟨l, rfl⟩ := exists_label r
  rw [toOrientation_order, Label.order_lt]
  revert l a b
  decide

/-- Rankings are determined by their orientation. -/
theorem toOrientation_injective : Function.Injective toOrientation := fun r s h =>
  MathlibExt.Order.StrictTotalOrder.ext <| funext fun a => funext fun b => propext <|
    (orientLt_toOrientation r a b).symm.trans (h ▸ orientLt_toOrientation s a b)

/-- The orientations of rankings are exactly the transitive orientations. -/
theorem range_toOrientation : Set.range toOrientation = {o | IsTransitive o} := by
  ext o
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨l, rfl⟩ := exists_label r
    rw [Set.mem_ofPred_eq, toOrientation_order]
    revert l
    decide
  · intro ho
    have key : ∀ o : Orientation, IsTransitive o →
        ∃ l : Label, (fun k => decide (l.rank (pairFst k) < l.rank (pairSnd k))) = o := by
      decide
    obtain ⟨l, hl⟩ := key o ho
    exact ⟨l.order, (toOrientation_order l).trans hl⟩

/-- **Six of eight.** The rankings correspond to the `6` transitive orientations. -/
theorem card_ranking_eq_card_transitive :
    Nat.card Ranking3 = (Finset.univ.filter IsTransitive).card ∧ Nat.card Ranking3 = 6 := by
  refine ⟨?_, card_ranking3⟩
  rw [Nat.card_congr (Equiv.ofInjective _ toOrientation_injective), range_toOrientation,
    Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  rfl

/-- Labeled profiles of three voters: `6 ^ 3 = 216`. -/
theorem card_profile : Nat.card (Profile (Fin 3) (Fin 3)) = 216 := by
  rw [Nat.card_fun, card_ranking3, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- The labeled rankings, as an equivalence. -/
noncomputable def labelEquiv : Label ≃ Ranking3 :=
  Equiv.ofBijective Label.order ⟨order_injective, fun r => (exists_label r).imp fun _ h => h.symm⟩

/-- Multisets of three ballots, drawn from the six ranking types: `choose 8 3 = 56`. -/
theorem card_ballot_multisets :
    Nat.card {m : Multiset Ranking3 // Multiset.card m = 3} = 56 := by
  change Nat.card (Sym Ranking3 3) = 56
  rw [← Nat.card_congr (Sym.equivCongr labelEquiv), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose]
  decide

/-- The multiset of ballots of a profile. -/
def ballots (P : Profile (Fin 3) (Fin 3)) : Sym Ranking3 3 :=
  ⟨Finset.univ.val.map P, by simp⟩

/-- Relabeling the voters does not change the ballot multiset. -/
theorem ballots_comp_perm (P : Profile (Fin 3) (Fin 3)) (π : Equiv.Perm (Fin 3)) :
    ballots (P ∘ π) = ballots P := by
  apply Subtype.ext
  change Finset.univ.val.map (P ∘ π) = Finset.univ.val.map P
  have h : (Finset.univ.val.map π : Multiset (Fin 3)) = Finset.univ.val := by
    change Multiset.map (⇑π.toEmbedding) Finset.univ.val = _
    rw [← Finset.map_val, Finset.map_univ_equiv]
  rw [← Multiset.map_map, h]

/-- Every multiset of three ballots is the ballot multiset of a labeled profile. -/
theorem ballots_surjective : Function.Surjective ballots := by
  rintro ⟨m, hm⟩
  induction m using Quotient.inductionOn with
  | h l =>
    have hl : l.length = 3 := hm
    refine ⟨fun i => l.get (i.cast hl.symm), Subtype.ext ?_⟩
    change Finset.univ.val.map (fun i : Fin 3 => l.get (i.cast hl.symm)) = (l : Multiset Ranking3)
    rw [Fin.univ_val_map]
    exact congrArg _ ((List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l))

/-! ## Exercise 2.2: a fourth voter -/

/-- The cycle with a fourth voter `ACB`. -/
def fourBallots : Fin 4 → Label := ![.ABC, .BCA, .CAB, .ACB]

/-- The four-voter profile `ABC`, `BCA`, `CAB`, `ACB`. -/
def four : Profile (Fin 3) (Fin 4) := ofLabels fourBallots

theorem four_lt (i : Fin 4) (x y : Fin 3) :
    (four i).lt x y ↔ (fourBallots i).rank x < (fourBallots i).rank y :=
  Iff.rfl

/-- The first three voters are the Condorcet profile. -/
theorem four_extends_cycle : ∀ i : Fin 3, four i.castSucc = condorcetProfile i := by
  obtain ⟨h0, h1, h2⟩ := condorcetProfile_eq_labels
  intro i
  fin_cases i
  exacts [h0.symm, h1.symm, h2.symm]

/-- Supporters of each ordered pair. -/
theorem four_supporters :
    supporters four 0 1 = {0, 2, 3} ∧ supporters four 1 0 = {1} ∧
      supporters four 0 2 = {0, 3} ∧ supporters four 2 0 = {1, 2} ∧
      supporters four 1 2 = {0, 1} ∧ supporters four 2 1 = {2, 3} := by
  simp only [supporters_eq_rank four_lt]
  decide

/-- **Margins** `net(A,B) = 2`, `net(A,C) = 0`, `net(B,C) = 0`. -/
theorem four_margins :
    netPreference four 0 1 = 2 ∧ netPreference four 0 2 = 0 ∧ netPreference four 1 2 = 0 ∧
      netPreference four 1 0 = -2 ∧ netPreference four 2 0 = 0 ∧ netPreference four 2 1 = 0 := by
  simp only [netPreference_eq_rank four_lt]
  decide

/-- The majority relation has one edge: `A` beats `B`. -/
theorem four_majorityPrefers_iff (a b : Fin 3) : MajorityPrefers four a b ↔ a = 0 ∧ b = 1 := by
  rw [majorityPrefers_iff_rank four_lt]
  revert a b
  decide

/-- `A` is not a Condorcet winner, since it does not beat `C`; nor is any other alternative. -/
theorem four_no_condorcetWinner : ∀ a, ¬ IsCondorcetWinner four a := by
  intro a h
  have h' : ∀ b, b ≠ a → a = 0 ∧ b = 1 := fun b hb => (four_majorityPrefers_iff a b).mp (h b hb)
  clear h
  revert a
  decide

/-- The majority relation is not a ranking: it does not compare `A` and `C`. -/
theorem four_majority_not_ranking :
    ¬ ∃ r : Ranking3, ∀ a b, r.lt a b ↔ MajorityPrefers four a b := by
  rintro ⟨r, hr⟩
  rcases r.total (by decide : (0 : Fin 3) ≠ 2) with h | h
  · exact absurd ((four_majorityPrefers_iff 0 2).mp ((hr 0 2).mp h)) (by decide)
  · exact absurd ((four_majorityPrefers_iff 2 0).mp ((hr 2 0).mp h)) (by decide)

/-! ## Exercises 3.1 and 4.1: three `ABC` voters and two `BCA` voters -/

/-- Ballots `ABC, ABC, ABC, BCA, BCA`. -/
def fiveBallots : Fin 5 → Label := ![.ABC, .ABC, .ABC, .BCA, .BCA]

/-- The five-voter profile of Exercises 3.1 and 4.1. -/
def five : Profile (Fin 3) (Fin 5) := ofLabels fiveBallots

theorem five_lt (i : Fin 5) (x y : Fin 3) :
    (five i).lt x y ↔ (fiveBallots i).rank x < (fiveBallots i).rank y :=
  Iff.rfl

/-- **Margins** `net(A,B) = 1`, `net(A,C) = 1`, `net(B,C) = 5`. -/
theorem five_margins :
    netPreference five 0 1 = 1 ∧ netPreference five 0 2 = 1 ∧ netPreference five 1 2 = 5 ∧
      netPreference five 1 0 = -1 ∧ netPreference five 2 0 = -1 ∧
      netPreference five 2 1 = -5 := by
  simp only [netPreference_eq_rank five_lt]
  decide

/-- **Copeland scores** `2, 0, -2`. -/
theorem five_copeland : copelandScore five = ![2, 0, -2] := by
  rw [copelandScore_eq_rank five_lt (Fintype.card_fin 5)]
  funext a
  revert a
  decide

/-- Plurality scores `3, 2, 0` on the same profile object. -/
theorem five_plurality : scoringScore pluralityVec five = ![3, 2, 0] := by
  rw [scoringScore_eq_rank five_lt]
  funext a
  revert a
  decide

/-- **Borda scores** `6, 7, 2`, from the library `bordaScore`. -/
theorem five_borda : (fun a => (bordaScore five a : ℤ)) = ![6, 7, 2] := by
  funext a
  rw [bordaScore_eq_rank five_lt]
  revert a
  decide

/-- `A` is the Condorcet winner: it beats `B` and `C` three to two. -/
theorem five_isCondorcetWinner :
    IsCondorcetWinner five 0 ∧ (supporters five 0 1).card = 3 ∧ (supporters five 0 2).card = 3 := by
  refine ⟨(isCondorcetWinner_iff five 0).mpr ?_, ?_⟩
  · intro b hb
    rw [netPreference_eq_rank five_lt]
    revert b
    decide
  · simp only [supporters_eq_rank five_lt]
    decide

/-- A maximin score from its attained value and lower bound. -/
theorem maximinScore_eq_of {V : Type*} [Fintype V] (P : Profile (Fin 3) V) (a : Fin 3) (v : ℤ)
    (hmem : ∃ b, b ≠ a ∧ netPreference P a b = v) (hle : ∀ b, b ≠ a → v ≤ netPreference P a b) :
    maximinScore P a = v := by
  unfold maximinScore
  apply le_antisymm
  · obtain ⟨b, hb, rfl⟩ := hmem
    exact Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, rfl⟩)
  · apply Finset.le_min'
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hle b (Finset.mem_erase.mp hb).1

/-- Maximin scores read off a margin table. -/
theorem maximinScore_eq_of_table {V : Type*} [Fintype V] (P : Profile (Fin 3) V)
    (N : Fin 3 → Fin 3 → ℤ) (hN : ∀ a b, netPreference P a b = N a b) (v : Fin 3 → ℤ)
    (hv : ∀ a, (∃ b, b ≠ a ∧ N a b = v a) ∧ ∀ b, b ≠ a → v a ≤ N a b) :
    maximinScore P = v := by
  funext a
  refine maximinScore_eq_of P a (v a) ?_ ?_
  · obtain ⟨b, hb, h⟩ := (hv a).1
    exact ⟨b, hb, (hN a b).trans h⟩
  · intro b hb
    rw [hN]
    exact (hv a).2 b hb

/-- **Maximin scores** `1, -1, -5`. -/
theorem five_maximin : maximinScore five = ![1, -1, -5] :=
  maximinScore_eq_of_table five _ (netPreference_eq_rank five_lt) _ (by decide)

/-- Winner sets read off an explicit score vector. -/
theorem winners_eq_singleton_of_vec (s : Fin 3 → ℤ) (a : Fin 3)
    (h : ∀ x, (∀ b, s b ≤ s x) ↔ x = a) : winners s = {a} := by
  ext x
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h x

/-- **One profile, two winners.** Plurality, Copeland and maximin elect `{A}`; Borda elects
`{B}`. -/
theorem five_winners :
    winners (scoringScore pluralityVec five) = {0} ∧ winners (copelandScore five) = {0} ∧
      winners (maximinScore five) = {0} ∧ winners (fun a => (bordaScore five a : ℤ)) = {1} := by
  rw [five_plurality, five_copeland, five_maximin, five_borda]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact winners_eq_singleton_of_vec _ _ (by decide)

/-- The library's Condorcet-consistency theorems give the same winner sets. -/
example : winners (copelandScore five) = {0} ∧ winners (maximinScore five) = {0} :=
  ⟨winners_copelandScore_of_isCondorcetWinner five five_isCondorcetWinner.1,
    winners_maximinScore_of_isCondorcetWinner five five_isCondorcetWinner.1⟩

/-- Borda does not elect the Condorcet winner here. -/
theorem five_condorcet_not_borda :
    IsCondorcetWinner five 0 ∧ 0 ∉ winners (fun a => (bordaScore five a : ℤ)) := by
  refine ⟨five_isCondorcetWinner.1, ?_⟩
  rw [five_winners.2.2.2]
  decide

/-- On the cycle maximin also ties all three alternatives, each with worst margin `-1`. -/
theorem cycle_maximin :
    maximinScore condorcetProfile = (fun _ => -1) ∧
      winners (maximinScore condorcetProfile) = Finset.univ := by
  have h : maximinScore condorcetProfile = (fun _ => -1) :=
    maximinScore_eq_of_table condorcetProfile _ (netPreference_eq_rank condorcetProfile_lt_crank)
      _ (by decide)
  exact ⟨h, by rw [h, winners_const_fin3]⟩

/-! ## Exercise 3.2 -/

/-- **A score always has a winner on a nonempty finite set.** The alternatives maximizing an
integer score form a nonempty set; there need not be a unique maximizer. -/
theorem exists_score_winner {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (score : X → ℤ) : (winners score).Nonempty := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y => hx y (Finset.mem_univ y)⟩⟩

/-- With no alternatives the winner set is empty. -/
theorem winners_fin_zero (s : Fin 0 → ℤ) : winners s = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a _ => a.elim0

/-- The capstone rotation `CyclicRankAggregation.rot` (`A ↦ B ↦ C ↦ A`) fixes no alternative. -/
theorem rot_ne : ∀ x : Fin 3, rot x ≠ x := by
  decide

/-- **No resolute choice at the cycle is anonymous and neutral.** For any rule `f` returning one
alternative, invariance under the one relabeling of the voters and covariance under the one
rotation of the alternatives that the capstone's `relabel_rot_condorcetProfile` relates already
contradict each other at the Condorcet profile: `f P = rot (f P)`, but `rot` fixes nothing. -/
theorem not_anonymous_and_neutral_at_cycle (f : Profile (Fin 3) (Fin 3) → Fin 3)
    (hAnon : f (fun i => condorcetProfile (rot i)) = f condorcetProfile)
    (hNeutral : f (fun i => relabel rot (condorcetProfile i)) = rot (f condorcetProfile)) :
    False := by
  rw [relabel_rot_condorcetProfile, hAnon] at hNeutral
  exact rot_ne _ hNeutral.symm

/-- **Resolute corollary of the capstone's `anonymous_neutral_cycle`.** A rule returning one
alternative is never both anonymous and neutral in the capstone's sense (`Anonymous3`,
`Neutral3` of the singleton rule): on the cycle such a rule returns no alternative or all
three, never exactly one. -/
theorem no_anonymous_neutral_resolute_rule (f : Profile (Fin 3) (Fin 3) → Fin 3) :
    ¬ (Anonymous3 (fun P => {f P}) ∧ Neutral3 (fun P => {f P})) := by
  rintro ⟨hA, hN⟩
  rcases anonymous_neutral_cycle _ hA hN with h | h
  · exact Finset.singleton_ne_empty _ h
  · have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    exact absurd this (by decide)

/-- The pointwise conditions of a resolute rule give the capstone's `Anonymous3` and
`Neutral3` for its singleton rule. -/
theorem anonymous3_neutral3_singleton (f : Profile (Fin 3) (Fin 3) → Fin 3)
    (hAnon : ∀ (τ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)),
      f (fun i => P (τ i)) = f P)
    (hNeutral : ∀ (σ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)),
      f (fun i => relabel σ (P i)) = σ (f P)) :
    Anonymous3 (fun P => {f P}) ∧ Neutral3 (fun P => {f P}) :=
  ⟨fun τ P => by
    beta_reduce
    rw [hAnon τ P], fun σ P => by
    beta_reduce
    rw [hNeutral σ P, Finset.map_singleton]
    rfl⟩

/-- Hence no resolute rule is anonymous and neutral on every profile. -/
example (f : Profile (Fin 3) (Fin 3) → Fin 3)
    (hAnon : ∀ (τ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)),
      f (fun i => P (τ i)) = f P)
    (hNeutral : ∀ (σ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)),
      f (fun i => relabel σ (P i)) = σ (f P)) : False :=
  no_anonymous_neutral_resolute_rule f (anonymous3_neutral3_singleton f hAnon hNeutral)

/-- On the Condorcet cycle, the alphabetical plurality tie-break chooses `A`. The rotation
moves `A` to a different alternative. -/
example : tieBreak stdPrio (winners (scoringScore pluralityVec condorcetProfile)) = {0} ∧
    rot 0 ≠ 0 :=
  ⟨cycle_tieBreak.1, rot_ne 0⟩

end

end MathlibExtTest.GameTheory.SocialChoice.CourseWeeksOneToFour
