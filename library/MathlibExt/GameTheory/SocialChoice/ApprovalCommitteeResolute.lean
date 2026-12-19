/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFoundedSet

/-!
# Resolute approval-based committee rules

An approval election (Aziz et al., §2) has a finite set of voters, a finite set `C` of
candidates, an approval ballot `A i ⊆ C` (possibly empty) for each voter `i`, and a committee
size `k`; a committee is a `k`-subset `W` of `C`. The rules AV, SAV, PAV, MAV and GreedyAV of
§2.1 are the winner predicates of `MathlibExt.GameTheory.SocialChoice.ApprovalCommittee`. As §2
assumes, ties are broken by a deterministic procedure: given a strict total order on committees,
`resoluteApprovalCommittee` selects the least winning committee of a rule.

## Main definitions

* `resoluteApprovalCommittee A k hk rule tiebreak`: the winning committee of `rule` for
  `(A, k)` that is least for `tiebreak`.

## Main results

* `exists_isApprovalCommitteeWinner`: every rule has a winning committee when `k ≤ |C|`.

## References

* H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified representation
  in approval-based committee voting*, Social Choice and Welfare 48 (2017); arXiv:1407.8269.
  §2 (the model and the deterministic tie-breaking convention) and §2.1 (the rules).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open MathlibExt.Order (StrictTotalOrder)

-- The five approval-based committee rules of §2.1.
inductive ApprovalCommitteeRule : Type
  | AV | SAV | PAV | MAV | GreedyAV

variable {V C : Type*} [Fintype V]

private theorem exists_card_eq_forall_le [Fintype C] {β : Type*} [LinearOrder β]
    (f : Finset C → β) {k : ℕ} (hk : k ≤ Fintype.card C) :
    ∃ W : Finset C, W.card = k ∧ ∀ W' : Finset C, W'.card = k → f W' ≤ f W := by
  have hne : (Finset.powersetCard k (Finset.univ : Finset C)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image _ f hne
  exact ⟨W, (Finset.mem_powersetCard.mp hW).2, fun W' hW' =>
    hmax W' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'⟩)⟩

private theorem exists_card_eq_forall_ge [Fintype C] {β : Type*} [LinearOrder β]
    (f : Finset C → β) {k : ℕ} (hk : k ≤ Fintype.card C) :
    ∃ W : Finset C, W.card = k ∧ ∀ W' : Finset C, W'.card = k → f W ≤ f W' := by
  have hne : (Finset.powersetCard k (Finset.univ : Finset C)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image _ f hne
  exact ⟨W, (Finset.mem_powersetCard.mp hW).2, fun W' hW' =>
    hmin W' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'⟩)⟩

variable [DecidableEq C]

-- The winner predicate of each rule, before tie-breaking.
def IsApprovalCommitteeWinner (A : V → Finset C) (k : ℕ) (W : Finset C) :
    ApprovalCommitteeRule → Prop
  | .AV => IsAVCommittee A k W
  | .SAV => IsSAVCommittee A k W
  | .PAV => IsPAVCommittee A k W
  | .MAV => IsMAVCommittee A k W
  | .GreedyAV => IsGreedyAVRun A k W

/-- **Approval-based committee rules have winners.** For every committee size `k ≤ |C|`, each of
AV, SAV, PAV, MAV and GreedyAV has a winning committee for `(A, k)`. -/
theorem exists_isApprovalCommitteeWinner [Fintype C] (A : V → Finset C) {k : ℕ}
    (hk : k ≤ Fintype.card C) (rule : ApprovalCommitteeRule) :
    ∃ W, IsApprovalCommitteeWinner A k W rule := by
  cases rule
  · exact exists_card_eq_forall_le (avScore A) hk
  · exact exists_card_eq_forall_le (savScore A) hk
  · exact exists_card_eq_forall_le (pavScore A) hk
  · exact exists_card_eq_forall_ge (mavScore A) hk
  · exact exists_isGreedyAVRun A hk

-- A winning committee that is least for the tie-breaking order.
theorem exists_least_isApprovalCommitteeWinner [Fintype C] (A : V → Finset C) {k : ℕ}
    (hk : k ≤ Fintype.card C) (rule : ApprovalCommitteeRule)
    (tiebreak : StrictTotalOrder (Finset C)) :
    ∃ W, IsApprovalCommitteeWinner A k W rule ∧
      ∀ W' : Finset C, IsApprovalCommitteeWinner A k W' rule → W = W' ∨ tiebreak.lt W W' := by
  obtain ⟨W, hW, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl tiebreak.lt).has_min
    {W | IsApprovalCommitteeWinner A k W rule} (exists_isApprovalCommitteeWinner A hk rule)
  refine ⟨W, hW, fun W' hW' => ?_⟩
  by_cases h : W = W'
  · exact Or.inl h
  · exact (tiebreak.total h).elim Or.inr fun h' => absurd h' (hmin W' hW')

/-- **Approval-based committee elections.** An approval election has a finite set `V` of voters,
a finite set `C` of candidates, an approval ballot `A i ⊆ C` (possibly empty) for each voter `i`,
and a committee size `k ≤ |C|` (`hk`); a committee is a `k`-subset `W` of `C`. The winners of
`rule` are: for AV, the `k`-subsets maximizing `∑ i, |A i ∩ W|` (`IsAVCommittee`); for SAV,
those maximizing `∑ i, |W ∩ A i| / |A i|`, where an empty ballot contributes `0`
(`IsSAVCommittee`); for PAV, those maximizing `∑ i, H (|W ∩ A i|)` with `H` the harmonic
numbers (`IsPAVCommittee`); for MAV, those minimizing `max i, |W \ A i| + |A i \ W|`, which is
`0` when there are no voters (`IsMAVCommittee`); and for GreedyAV, the committees reached after
`k` rounds from `∅`, each round adding a candidate outside `W` approved by the most voters who
approve no member of `W`, with any candidate allowed once that count is `0` (`IsGreedyAVRun`).
Each rule has a winner (`exists_isApprovalCommitteeWinner`), and the rule is made resolute by
a tie-breaking order `tiebreak` on committees: this is a winning committee `W` with `W = W'`
or `tiebreak.lt W W'` for every winning committee `W'`. The source's assumptions `n ≥ 1` and
`1 ≤ k` are not needed.

Source: H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
Representation in Approval-Based Committee Voting*, Soc. Choice Welf. 48 (2017), §2 (the model
and the deterministic tie-breaking convention) and §2.1 (the rules AV, SAV, PAV, GreedyAV and
MAV); arXiv:1407.8269. -/
noncomputable def resoluteApprovalCommittee [Fintype C] (A : V → Finset C) (k : ℕ)
    (hk : k ≤ Fintype.card C) (rule : ApprovalCommitteeRule)
    (tiebreak : StrictTotalOrder (Finset C)) :
    {W : Finset C // IsApprovalCommitteeWinner A k W rule ∧
      ∀ W' : Finset C, IsApprovalCommitteeWinner A k W' rule → W = W' ∨ tiebreak.lt W W'} :=
  ⟨_, (exists_least_isApprovalCommitteeWinner A hk rule tiebreak).choose_spec⟩

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
