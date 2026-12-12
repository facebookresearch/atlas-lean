/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.Black

/-!
# Condorcet domains

A domain is a set of available strict orders, not a set of candidates. Its majority guarantee
quantifies over every odd finite electorate, allowing arbitrarily many occurrences of a ballot.
Karpov, Markström, Riis and Zhou, *Improved lower bounds for the maximum size of Condorcet
domains* (2026), §2, arXiv:2601.07336. No extremal conjecture is assumed here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.Order (StrictTotalOrder)
open ArrowWanted (Profile)
open CondorcetCycle (MajorityPrefers)

/-- A set of strict total orders on which strict majority is transitive for every profile with
an odd number of voters. Source: Karpov et al. (2026), §2. -/
def IsCondorcetDomain {X : Type*} (D : Set (StrictTotalOrder X)) : Prop :=
  ∀ (n : ℕ), Odd n → ∀ P : Profile X (Fin n), (∀ i, P i ∈ D) →
    ∀ a b c : X, MajorityPrefers P a b → MajorityPrefers P b c → MajorityPrefers P a c

/-- Removing admissible ballots preserves the majority guarantee. -/
theorem IsCondorcetDomain.mono {X : Type*} {D E : Set (StrictTotalOrder X)}
    (hE : IsCondorcetDomain E) (hDE : D ⊆ E) : IsCondorcetDomain D :=
  fun n ho P hP => hE n ho P fun i => hDE (hP i)

/-- If each admissible ballot is single-peaked on the same linear axis, the domain is a
Condorcet domain. Source: D. Black, *On the Rationale of Group Decision-making* (1948);
Karpov et al. (2026), §1. -/
theorem isCondorcetDomain_of_singlePeaked {X : Type*} [LinearOrder X]
    {D : Set (StrictTotalOrder X)}
    (hD : ∀ r ∈ D, IsSinglePeaked (fun _ : Unit => r)) : IsCondorcetDomain D := by
  intro n ho P hP a b c hab hbc
  have hSP : IsSinglePeaked P := fun i => hD (P i) (hP i) ()
  exact majorityPrefers_trans_of_singlePeaked P hSP (by simpa using ho) hab hbc

/-- A domain on three alternatives containing all three cyclic rotations cannot be a Condorcet
domain: the three-voter obstruction witnesses nontransitivity.
Source: Nisan (2007), *Algorithmic Game Theory*, §9.2.1 (Condorcet's paradox). -/
theorem not_isCondorcetDomain_of_cyclic {D : Set (StrictTotalOrder (Fin 3))}
    (hD : ∀ i, CondorcetCycle.cycOrder i ∈ D) : ¬ IsCondorcetDomain D := by
  intro h
  have bad := h 3 (by decide) CondorcetCycle.condorcetProfile hD 0 1 2
    CondorcetCycle.condorcet_maj01 CondorcetCycle.condorcet_maj12
  exact CondorcetCycle.condorcet_nmaj02 bad

end MathlibExt.GameTheory.SocialChoice
