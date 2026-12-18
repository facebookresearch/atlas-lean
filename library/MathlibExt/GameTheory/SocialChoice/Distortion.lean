/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Set.Finite.Basic

/-!
# Distortion of a voting rule

Voters hold nonnegative integer utilities for the candidates but report only rankings. The
distortion of a voting rule measures, in the worst case over utility profiles in which every
voter's utilities have the same positive sum and over rankings consistent with them, the ratio
between the largest total utility of a candidate and the total utility of the elected candidate,
with ties in the election broken toward a candidate of least total utility. A rule has unbounded
distortion when, for some number of candidates, this ratio exceeds every bound for infinitely
many numbers of voters.

## Main definitions

* `CardinalProfile C N`: the utilities `u i j ∈ ℕ` of voters `i : N` for candidates `j : C`.
* `totalUtility u j`: the total utility `∑ᵢ u i j` of the candidate `j`.
* `IsDerived u P`: the ranking profile `P` ranks `j₁` above `j₂` for voter `i` whenever
  `u i j₂ < u i j₁`.
* `distortion F`: the distortion of a voting rule `F`, given by its winner sets, in `ℝ≥0∞`.
* `scoringRule α`, `bordaRule`, `vetoRule`: positional scoring rules with integer scores, built
  from `scoringScore` and `winners`.
* `HasUnboundedDistortion F`: unbounded distortion of a family of voting rules indexed by the
  numbers of candidates and voters.

## Implementation notes

A voting rule is given by its winner sets, `Profile C N → Finset C`; a rule that elects a single
candidate `F(≻)` is the rule with winner sets `{F(≻)}`. The distortion takes the least total
utility over the winner set, which is the source's convention of breaking ties toward a candidate
of least total utility, and divides in `ℝ≥0∞`, where `a / 0 = ∞` for `a > 0`, as in the source.

## References

* A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in
  *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149,
  Springer, 2006, 317–331 (the version read: the published version, on A. D. Procaccia's page),
  Sections 2 and 3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.Distortion

open MathlibExt.GameTheory.SocialChoice MathlibExt.GameTheory.SocialChoice.ArrowWanted
open scoped ENNReal

variable {C N : Type*}

/-- **Cardinal profile.** A cardinal profile for candidates `C` and voters `N` assigns to each
voter `i` and candidate `j` a utility `u i j ∈ {0, 1, 2, …}`.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 3, the set `U` of cardinal preferences and the profiles
`u ∈ U^N`. -/
abbrev CardinalProfile (C N : Type*) := N → C → ℕ

/-- **Total utility of a candidate.** For a cardinal profile `u` with finitely many voters, the
total utility of the candidate `j` is `u_j = ∑ᵢ u i j`, the sum over all voters.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 3, the totals `u_j`. -/
def totalUtility [Fintype N] (u : CardinalProfile C N) (j : C) : ℕ :=
  ∑ i, u i j

/-- **Ranking profile derived from a cardinal profile.** A profile `P` of strict rankings of the
candidates is derived from the cardinal profile `u` when every voter `i` ranks `j₁` above `j₂`
whenever `u i j₁ > u i j₂`. Candidates of equal utility may be ranked either way.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Definition 1; its second condition, that candidates of equal utility are
ranked one way or the other but not both, holds for every profile of strict rankings. -/
def IsDerived (u : CardinalProfile C N) (P : Profile C N) : Prop :=
  ∀ i j₁ j₂, u i j₂ < u i j₁ → (P i).lt j₁ j₂

/-- **Distortion of a voting rule.** For finitely many candidates and voters, let `F` be a voting
rule given by its winner sets: `F P` is the set of candidates among which the rule elects at the
ranking profile `P`. The distortion of `F` is the supremum, in `[0, ∞]`, of
`(max_j u_j) / (min_{c ∈ F P} u_c)` over all cardinal profiles `u` in which every voter's
utilities have the same sum `K ≥ 1` and all ranking profiles `P` derived from `u`, where `u_j` is
the total utility of `j`. The minimum over the winner set breaks ties in the election toward a
candidate of least total utility; a rule that elects one candidate `F(P)` is the rule with winner
sets `{F(P)}`. Division is that of `[0, ∞]`: `a / 0 = ∞` for `a > 0` and `0 / 0 = 0`, and an empty
winner set, whose minimum is `∞`, gives the ratio `0`.

Source: introduced here, for the distortion `Δⁿₘ(F)` of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Definition 2, which is stated there for
a social choice function, electing one candidate at each ranking profile, with ties in the
election broken in favour of a candidate of least total utility, and with `∞` for a zero
denominator and a positive numerator. -/
noncomputable def distortion [Fintype C] [Fintype N] (F : Profile C N → Finset C) : ℝ≥0∞ :=
  ⨆ (u : CardinalProfile C N) (K : ℕ) (_ : 1 ≤ K) (_ : ∀ i, ∑ j, u i j = K) (P : Profile C N)
    (_ : IsDerived u P),
    (⨆ j, (totalUtility u j : ℝ≥0∞)) / ⨅ c ∈ F P, (totalUtility u c : ℝ≥0∞)

/-- **Positional scoring rule.** Assume the candidate set and the electorate are finite. For integer
scores `α₁, α₂, …` (the score `α l` for position `l`, counted from `1`), the scoring rule gives a
candidate `α l` points from each voter who ranks it in position `l`, and its winner set at a ranking
profile is the set of candidates of maximal total score: the winner set (`winners`) of the scoring
score (`scoringScore`) with score vector `w k = α (k + 1)` for the `0`-based positions `k`.

Source: introduced here, for the scoring protocols of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Section 2.1, which are stated there for
a score vector `α = ⟨α₁, …, αₘ⟩` with no number type fixed, electing a candidate of maximal
score. -/
noncomputable def scoringRule [Fintype C] [DecidableEq C] [Fintype N] (α : ℕ → ℤ)
    (P : Profile C N) : Finset C :=
  winners (scoringScore (fun k => α (k + 1)) P)

/-- **Borda rule.** With a finite electorate and $m$ candidates, the Borda rule is the positional
scoring rule with scores `α l = m - l` for the positions `l = 1, …, m`, that is, the scoring score
with the Borda vector `m - 1 - k` for the `0`-based positions `k`.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 2.1, Borda, `α = ⟨m − 1, m − 2, …, 0⟩`. -/
noncomputable def bordaRule [Fintype C] [DecidableEq C] [Fintype N] :
    Profile C N → Finset C :=
  scoringRule fun l => (Fintype.card C : ℤ) - l

/-- **Veto rule.** With a finite electorate and $m$ candidates, the veto rule is the positional
scoring rule with scores `α 1 = ⋯ = α (m - 1) = 1` and `α m = 0`: each voter gives one point to
every candidate except the one it ranks last.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 2.1, Veto, `α = ⟨1, …, 1, 0⟩`. -/
noncomputable def vetoRule [Fintype C] [DecidableEq C] [Fintype N] :
    Profile C N → Finset C :=
  scoringRule fun l => if l < Fintype.card C then 1 else 0

/-- **Unbounded distortion.** Let `F` be a family of voting rules, given by their winner sets,
with `F m n` the rule for the candidates `Fin m` and the voters `Fin n`. The family has unbounded
distortion when there is a number of candidates `m` such that, for every natural number `k`, the
distortion of `F m n` exceeds `k` for infinitely many numbers of voters `n`.

Source: introduced here, for the unbounded distortion of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Definition 3, which is stated there for
a social choice function defined for every number of voters and of candidates (for scoring
protocols, with one score vector for each number of candidates, footnote 4 of Section 2.1). -/
def HasUnboundedDistortion (F : ∀ m n : ℕ, Profile (Fin m) (Fin n) → Finset (Fin m)) : Prop :=
  ∃ m, ∀ k : ℕ, {n : ℕ | (k : ℝ≥0∞) < distortion (F m n)}.Infinite

end MathlibExt.GameTheory.SocialChoice.Distortion
