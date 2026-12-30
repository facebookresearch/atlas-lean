/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Order.Lattice.Nat

/-!
# Condorcet winning sets and the Condorcet dimension

For a profile of strict preferences of finitely many voters, a set `S` of alternatives is a
Condorcet winning set when, for every alternative `a` outside `S`, fewer than half of the voters
rank `a` above every member of `S`. The Condorcet dimension of the profile is the least size of a
Condorcet winning set.

## Main definitions

* `IsCondorcetWinningSet P S`: the finite set `S` of alternatives is a Condorcet winning set of the
  profile `P`.
* `condorcetDimension P`: the least size of a Condorcet winning set of `P`.

## Main statements

* `isCondorcetWinningSet_iff`: `S` is a Condorcet winning set exactly when every alternative
  outside `S` is ranked below some member of `S` by more than half of the voters.
* `isCondorcetWinningSet_univ` and `not_isCondorcetWinningSet_empty`: the set of all alternatives
  is a Condorcet winning set, and the empty set is not one when there is an alternative.
* `condorcetDimension_le`, `exists_isCondorcetWinningSet_card_eq_condorcetDimension` and
  `one_le_condorcetDimension`: the Condorcet dimension is the least size of a Condorcet winning set,
  and it is at least `1` when there are finitely many alternatives and at least one.
* `isCondorcetWinningSet_singleton_iff` and `condorcetDimension_eq_one_iff`: a singleton `{a}` is a
  Condorcet winning set exactly when `a` is a Condorcet winner, and the Condorcet dimension is `1`
  exactly when a Condorcet winner exists.

## References

* [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives based on
  the Condorcet criterion* (§2)][elkind2011choosing]
-/

public section

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted

variable {Alt Voter : Type*}

open Classical in
/-- **Condorcet winning set.** For a profile `P` of strict preferences of finitely many voters
over the alternatives, a finite set `S` of alternatives is a Condorcet winning set when every
alternative `a ∉ S` is ranked above every member of `S` by fewer than half of the voters:
$2 \cdot |\{i : a \succ_i s \text{ for every } s \in S\}| < |\mathrm{Voter}|$, where $a \succ_i s$
is `(P i).lt a s`.

Source: the ATLAS roadmap page *Condorcet winning sets and the Condorcet dimension*;
[E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives based on
the Condorcet criterion* (§2, Definition 1, the $\tfrac12$-winning sets,
p. 187)][elkind2011choosing] states the condition in the equivalent form of
`isCondorcetWinningSet_iff`. -/
def IsCondorcetWinningSet [Fintype Voter] (P : Profile Alt Voter) (S : Finset Alt) : Prop :=
  ∀ a ∉ S, 2 * (Finset.univ.filter fun i => ∀ s ∈ S, (P i).lt a s).card < Fintype.card Voter

/-- **Condorcet dimension.** The least size of a Condorcet winning set of the profile `P`. When
there are finitely many alternatives, a Condorcet winning set exists
(`isCondorcetWinningSet_univ`) and the least size is attained
(`exists_isCondorcetWinningSet_card_eq_condorcetDimension`); when no finite set of alternatives is
a Condorcet winning set, the value is `0`, the infimum of the empty set of natural numbers.

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, the Condorcet dimension $\dim_C(P)$,
p. 187)][elkind2011choosing]; the ATLAS roadmap page *Condorcet winning sets and the Condorcet
dimension*. -/
noncomputable def condorcetDimension [Fintype Voter] (P : Profile Alt Voter) : ℕ :=
  sInf {k | ∃ S : Finset Alt, IsCondorcetWinningSet P S ∧ S.card = k}

open Classical in
/-- **Unfolding Condorcet winning sets.** A finite set `S` of alternatives is a Condorcet winning
set of `P` exactly when every alternative `a ∉ S` is ranked above every member of `S` by fewer than
half of the voters.

Source: the ATLAS roadmap page *Condorcet winning sets and the Condorcet dimension*. -/
theorem isCondorcetWinningSet_def [Fintype Voter] (P : Profile Alt Voter) (S : Finset Alt) :
    IsCondorcetWinningSet P S ↔
      ∀ a ∉ S, 2 * (Finset.univ.filter fun i => ∀ s ∈ S, (P i).lt a s).card <
        Fintype.card Voter :=
  Iff.rfl

open Classical in
/-- **Condorcet winning sets through covering voters.** A finite set `S` of alternatives is a
Condorcet winning set of `P` exactly when every alternative `a ∉ S` is ranked below some member of
`S` by more than half of the voters:
$|\mathrm{Voter}| < 2 \cdot |\{i : s \succ_i a \text{ for some } s \in S\}|$. Different voters may
rank different members of `S` above `a`.

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, Definition 1, p. 187)][elkind2011choosing], whose definition
is the condition on the right; the ATLAS roadmap page *Condorcet winning sets and the Condorcet
dimension*. -/
theorem isCondorcetWinningSet_iff [Fintype Voter] (P : Profile Alt Voter) (S : Finset Alt) :
    IsCondorcetWinningSet P S ↔
      ∀ a ∉ S, Fintype.card Voter <
        2 * (Finset.univ.filter fun i => ∃ s ∈ S, (P i).lt s a).card := by
  rw [isCondorcetWinningSet_def]
  refine forall₂_congr fun a ha => ?_
  have hsplit : (Finset.univ.filter fun i => ∃ s ∈ S, (P i).lt s a) =
      Finset.univ.filter fun i => ¬ ∀ s ∈ S, (P i).lt a s := by
    refine Finset.filter_congr fun i _ => ?_
    constructor
    · rintro ⟨s, hs, hsa⟩ h
      exact (P i).irrefl a ((P i).trans (h s hs) hsa)
    · intro h
      by_contra hno
      refine h fun s hs => ?_
      have hne : a ≠ s := fun h => ha (h ▸ hs)
      rcases (P i).total hne with h' | h'
      · exact h'
      · exact absurd ⟨s, hs, h'⟩ hno
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Voter)) (fun i => ∀ s ∈ S, (P i).lt a s)
  rw [Finset.card_univ] at hcard
  rw [hsplit]
  omega

/-- **All alternatives form a Condorcet winning set.** With finitely many alternatives, the set of
all alternatives is a Condorcet winning set of every profile `P`.

Source: the ATLAS roadmap page *Condorcet winning sets and the Condorcet dimension*. -/
theorem isCondorcetWinningSet_univ [Fintype Alt] [Fintype Voter] (P : Profile Alt Voter) :
    IsCondorcetWinningSet P Finset.univ :=
  fun a ha => absurd (Finset.mem_univ a) ha

/-- **The empty set is not a Condorcet winning set.** When there is at least one alternative, the
empty set is not a Condorcet winning set of any profile `P`.

Source: the ATLAS roadmap page *Condorcet winning sets and the Condorcet dimension*, for a
nonempty set of voters. -/
theorem not_isCondorcetWinningSet_empty [Nonempty Alt] [Fintype Voter] (P : Profile Alt Voter) :
    ¬ IsCondorcetWinningSet P ∅ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty Alt›
  have h1 := (isCondorcetWinningSet_def P ∅).mp h a (Finset.notMem_empty a)
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
    Finset.card_univ] at h1
  omega

/-- **The Condorcet dimension is at most the size of every Condorcet winning set.** If `S` is a
Condorcet winning set of the profile `P`, then the Condorcet dimension of `P` is at most `|S|`.

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, the Condorcet dimension $\dim_C(P)$,
p. 187)][elkind2011choosing]. -/
theorem condorcetDimension_le [Fintype Voter] {P : Profile Alt Voter} {S : Finset Alt}
    (hS : IsCondorcetWinningSet P S) : condorcetDimension P ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- **The Condorcet dimension is attained.** With finitely many alternatives, every profile `P` has
a Condorcet winning set whose size is the Condorcet dimension of `P`.

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, the Condorcet dimension $\dim_C(P)$,
p. 187)][elkind2011choosing]; the ATLAS roadmap page *Condorcet winning sets and the Condorcet
dimension*. -/
theorem exists_isCondorcetWinningSet_card_eq_condorcetDimension [Finite Alt] [Fintype Voter]
    (P : Profile Alt Voter) :
    ∃ S : Finset Alt, IsCondorcetWinningSet P S ∧ S.card = condorcetDimension P := by
  have : Fintype Alt := Fintype.ofFinite Alt
  exact Nat.sInf_mem (s := {k | ∃ S : Finset Alt, IsCondorcetWinningSet P S ∧ S.card = k})
    ⟨Finset.univ.card, Finset.univ, isCondorcetWinningSet_univ P, rfl⟩

/-- **The Condorcet dimension is at least one.** With finitely many alternatives and at least one,
the Condorcet dimension of every profile `P` is at least `1`.

Source: the ATLAS roadmap page *Condorcet winning sets and the Condorcet dimension*, for a
nonempty set of voters. -/
theorem one_le_condorcetDimension [Finite Alt] [Nonempty Alt] [Fintype Voter]
    (P : Profile Alt Voter) : 1 ≤ condorcetDimension P := by
  obtain ⟨S, hS, hcard⟩ := exists_isCondorcetWinningSet_card_eq_condorcetDimension P
  rw [← hcard, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  rintro rfl
  exact not_isCondorcetWinningSet_empty P hS

/-- **Singleton Condorcet winning sets are Condorcet winners.** For every profile `P` and every
alternative `a`, the set `{a}` is a Condorcet winning set of `P` exactly when `a` is a Condorcet
winner of `P` (`IsCondorcetWinner`).

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, the example $\theta = \tfrac12$, $k = 1$,
p. 187)][elkind2011choosing]. -/
theorem isCondorcetWinningSet_singleton_iff [Fintype Voter] (P : Profile Alt Voter) (a : Alt) :
    IsCondorcetWinningSet P {a} ↔ IsCondorcetWinner P a := by
  classical
  rw [isCondorcetWinningSet_iff]
  unfold IsCondorcetWinner CondorcetCycle.MajorityPrefers CondorcetCycle.supporters
  simp only [Finset.mem_singleton, exists_eq_left]

/-- **Condorcet dimension one.** The Condorcet dimension of a profile `P` is `1` exactly when `P`
has a Condorcet winner (`IsCondorcetWinner`).

Source: [E. Elkind, J. Lang and A. Saffidine, *Choosing collectively optimal sets of alternatives
based on the Condorcet criterion* (§2, the example $\theta = \tfrac12$, $k = 1$,
p. 187)][elkind2011choosing]. -/
theorem condorcetDimension_eq_one_iff [Fintype Voter] (P : Profile Alt Voter) :
    condorcetDimension P = 1 ↔ ∃ a, IsCondorcetWinner P a := by
  constructor
  · intro h
    have hne : {k | ∃ S : Finset Alt, IsCondorcetWinningSet P S ∧ S.card = k}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      unfold condorcetDimension at h
      rw [hemp, Nat.sInf_empty] at h
      exact absurd h Nat.zero_ne_one
    obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
    have hcard1 : S.card = 1 := by
      unfold condorcetDimension at h
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact ⟨a, (isCondorcetWinningSet_singleton_iff P a).mp hS⟩
  · rintro ⟨a, ha⟩
    have hS := (isCondorcetWinningSet_singleton_iff P a).mpr ha
    have hle : condorcetDimension P ≤ 1 := by
      simpa using condorcetDimension_le hS
    have : Nonempty Alt := ⟨a⟩
    obtain ⟨S, hS', hcard⟩ :=
      Nat.sInf_mem (s := {k | ∃ S : Finset Alt, IsCondorcetWinningSet P S ∧ S.card = k})
        ⟨1, {a}, hS, Finset.card_singleton a⟩
    have hpos : 0 < S.card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact not_isCondorcetWinningSet_empty P hS'
    unfold condorcetDimension at hle ⊢
    omega

end MathlibExt.GameTheory.SocialChoice
