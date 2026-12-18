/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives
public import MathlibExt.GameTheory.SocialChoice.ArrowUnanimity

/-! # Arrow's theorem with unanimity on identical ballots, for any type of alternatives

Arrow's General Possibility Theorem is stated here in Nisan's strict-ranking formulation:
unanimity on identical ballots and independence of irrelevant alternatives force the social
ranking to equal one fixed voter's whole ballot. The set of alternatives need not be finite;
it must contain at least three elements. We also treat an empty electorate, for which unanimity
is impossible. That boundary case is an extension in this module.

For a nonempty finite electorate, the proof combines `ArrowWanted.isPareto_iff_unanimous_of_isIIA`
and `ArrowWanted.isDictator_iff_eq_ballot` with
`ArrowArbitraryAlternatives.arrow_impossibility_arbitrary_alternatives`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives

open MathlibExt.GameTheory.SocialChoice.ArrowWanted

universe u v

/--
**Arrow's theorem with unanimity on identical ballots, for any type of alternatives.** Let $A$
be any type of alternatives (not necessarily finite) containing three distinct elements, and let
$V$ be a finite type of voters. Let $F$ assign a strict total order $F(p)$ on $A$ to
every profile $p$ of strict total orders on $A$, one per voter. Suppose $F$ satisfies unanimity
($F$ returns $r$ whenever every voter submits the same order $r$) and independence of irrelevant
alternatives (the social comparison of $a$ and $b$ depends only on the voters' comparisons of
$a$ and $b$). Then $F$ is a dictatorship: some voter $v$ has $F(p) = p_v$ for every profile $p$.
Unlike `ArrowWanted.exists_eq_ballot_of_unanimous_of_isIIA`, this result does not require
finitely many alternatives or a nonempty electorate. The empty-electorate case is this module's
extension: no social welfare function can then return every identical ballot unchanged.

Primary source: K. J. Arrow, *Social Choice and Individual Values*, Wiley (1951; 2nd ed. 1963),
General Possibility Theorem. For the strict-ranking formulation with whole-ballot unanimity and
dictatorship, see N. Nisan, "Introduction to mechanism design (for computer scientists)", in
*Algorithmic Game Theory*, Cambridge University Press (2007), §9.2.3, Definition 9.2 and
Theorem 9.3.
-/
theorem exists_eq_ballot_of_unanimous_of_isIIA_arbitrary
    {Alt : Type u} {Voter : Type v} [Finite Voter]
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c) (F : SocialWelfareFunction Alt Voter)
    (hU : ∀ r, F (fun _ => r) = r) (hI : IsIIA F) : ∃ v, ∀ p, F p = p v := by
  rcases isEmpty_or_nonempty Voter with hV | hV
  · -- With no voters there is only one profile, so unanimity would identify all orders.
    exfalso
    obtain ⟨a, b, -, hab, -, -⟩ := hAlt
    obtain ⟨B⟩ := nonempty_strictTotalOrder Alt
    let R : StrictTotalOrder Alt := StrictTotalOrder.mk (fun x y => B.lt y x)
      (fun x => B.irrefl x) (fun h1 h2 => B.trans h2 h1) (fun h => (B.total h).symm)
    have hprof : (fun _ : Voter => B) = (fun _ => R) := funext fun i => isEmptyElim i
    have hBR : B = R := calc
      B = F (fun _ => B) := (hU B).symm
      _ = F (fun _ => R) := by rw [hprof]
      _ = R := hU R
    rcases B.total hab with h | h
    · have h' : R.lt a b := by rw [← hBR]; exact h
      exact B.irrefl a (B.trans h h')
    · have h' : R.lt b a := by rw [← hBR]; exact h
      exact B.irrefl b (B.trans h h')
  · obtain ⟨v, hv⟩ := arrow_impossibility_arbitrary_alternatives hAlt F
      ((isPareto_iff_unanimous_of_isIIA F hI).2 hU) hI
    exact ⟨v, (isDictator_iff_eq_ballot F v).1 hv⟩

end MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives
