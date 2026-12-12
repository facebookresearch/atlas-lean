/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked

/-!
# Single-peaked rules and their properties

On a closed real interval `[a, b]`, an alternative is weakly preferred to every
alternative under an ordinal single-peaked preference exactly when it is the peak.
For a rule on `[a, b]` for a finite electorate, strategy-proofness holds exactly when
no voter strictly prefers the outcome of a profile agreeing with the true profile off
that voter, unanimity holds exactly when every common-peak profile maps to the common
peak, and Pareto optimality holds exactly when no alternative is weakly preferred to
the outcome by all voters and strictly by some voter
(`MetaMathlibExt.ordinalSinglePeaked_rule_characterization`).

Source: James Schummer and Rakesh V. Vohra, "Mechanism Design without Money",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 10, §10.2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Single-peaked rules and their properties.** Let `[a, b]` be a closed real interval and `V`
a finite voter type. Under every ordinal single-peaked preference `P` on `[a, b]`, an
alternative `x` is weakly preferred to every alternative (in the preference preorder `P.order`,
where `P.order.le y x` means `x` is weakly preferred to `y`) if and only if `x` is the peak
`P.peak`. For a rule `f` on `[a, b]`, strategy-proofness holds exactly when no voter strictly
prefers, under the true profile, the outcome of a profile agreeing with it off that voter;
unanimity holds exactly when a profile whose every peak is `p` maps to `p`; and Pareto
optimality holds exactly when no alternative is weakly preferred to the outcome by all voters
and strictly by some voter.

Source: James Schummer and Rakesh V. Vohra, "Mechanism Design without Money",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 10, §10.2. -/
public theorem ordinalSinglePeaked_rule_characterization
    {a b : ℝ} {V : Type*} [Finite V]
    (f : MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule V a b) :
    (∀ (P : MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b)
      (x : Set.Icc a b),
      (∀ (y : Set.Icc a b), P.order.le y x) ↔ x = P.peak) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsStrategyProof f ↔
      ∀ (P Q : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b) (i : V),
        Set.EqOn P Q {i}ᶜ → ¬ (P i).order.lt (f P) (f Q)) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsUnanimous f ↔
      ∀ (P : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b)
        (p : Set.Icc a b),
        (∀ (i : V), (P i).peak = p) → f P = p) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsParetoOptimal f ↔
      ∀ (P : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b),
        ¬ ∃ (y : Set.Icc a b),
          (∀ (i : V), (P i).order.le (f P) y) ∧
          (∃ (i : V), (P i).order.lt (f P) y))
    := by
  refine ⟨?_, ?_, Iff.rfl, Iff.rfl⟩
  · intro P x
    constructor
    · intro h
      by_contra hne
      exact ((P.order.lt_iff_le_not_ge _ _).mp (P.lt_peak hne)).2 (h P.peak)
    · rintro rfl y
      rcases eq_or_ne y P.peak with rfl | hy
      · exact P.order.le_refl _
      · exact ((P.order.lt_iff_le_not_ge _ _).mp (P.lt_peak hy)).1
  · constructor
    · intro h P Q i hPQ
      exact h P i Q hPQ
    · intro h P i Q hPQ
      exact h P Q i hPQ

end

end MetaMathlibExt
