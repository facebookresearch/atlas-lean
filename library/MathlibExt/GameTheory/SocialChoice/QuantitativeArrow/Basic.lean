/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pairwise constitutions

A constitution chooses one winner for each pair of distinct alternatives at every
profile. A transitive outcome is represented by a ranking.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.QuantitativeArrow

open scoped BigOperators

/-- A strict ranking assigns each alternative its distinct rank position. -/
abbrev Ranking (k : ℕ) := Equiv.Perm (Fin k)

/-- An unordered pair of distinct alternatives, represented in increasing index order. -/
abbrev AlternativePair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- An unrestricted profile assigns a ranking to every voter. -/
abbrev Profile (k n : ℕ) := Fin n → Ranking k

/-- A pairwise social outcome; it need not be transitive. -/
abbrev SocialOutcome (k : ℕ) := AlternativePair k → Bool

/-- A constitution maps each profile to its pairwise social comparisons. -/
abbrev Constitution (k n : ℕ) := Profile k n → SocialOutcome k

/-- The comparisons induced by a ranking; true means the first alternative ranks higher. -/
def rankingOutcome {k : ℕ} (r : Ranking k) : SocialOutcome k :=
  fun p => decide (r p.val.1 < r p.val.2)

/-- Reverse all rank positions without relabeling alternatives. -/
def reverseRanking {k : ℕ} (r : Ranking k) : Ranking k :=
  r.trans Fin.revPerm

/-- Pairwise social comparisons depend only on voters' comparisons of that same pair. -/
def IndependentOfIrrelevantAlternatives {k n : ℕ} (F : Constitution k n) : Prop :=
  ∀ (p : AlternativePair k) (x y : Profile k n),
    (∀ i, rankingOutcome (x i) p = rankingOutcome (y i) p) → F x p = F y p

/-- A social outcome is transitive when it is the comparison vector of a ranking. -/
def TransitiveOutcome {k : ℕ} (o : SocialOutcome k) : Prop :=
  ∃ r : Ranking k, o = rankingOutcome r

/-- Transitivity at every profile. -/
def TransitiveConstitution {k n : ℕ} (F : Constitution k n) : Prop :=
  ∀ x : Profile k n, TransitiveOutcome (F x)

/-- Finite product-law weighted sum for an event, for the supplied ranking atom weights
(a probability when `μ` is a probability vector). -/
noncomputable def profileProbability {k n : ℕ} (μ : Ranking k → ℝ)
    (E : Profile k n → Prop) : ℝ := by
  classical
  exact ∑ x : Profile k n, if E x then ∏ i : Fin n, μ (x i) else 0

/-- Weighted sum (a probability when `μ` is a probability vector) of a nontransitive
social outcome under the product voting law. -/
noncomputable def paradoxProbability {k n : ℕ} (μ : Ranking k → ℝ)
    (F : Constitution k n) : ℝ :=
  profileProbability μ (fun x => ¬ TransitiveOutcome (F x))

/-- Weighted sum (a probability when `μ` is a probability vector) that two
constitutions disagree on at least one pair. -/
noncomputable def constitutionDistance {k n : ℕ} (μ : Ranking k → ℝ)
    (F G : Constitution k n) : ℝ :=
  profileProbability μ (fun x => F x ≠ G x)

/-- Pointwise equivalent events have equal product-law probabilities. -/
lemma profileProbability_congr {k n : ℕ} (μ : Ranking k → ℝ)
    {E H : Profile k n → Prop} (h : ∀ x, E x ↔ H x) :
    profileProbability μ E = profileProbability μ H := by
  classical
  unfold profileProbability
  exact Finset.sum_congr rfl (fun x _ => if_congr (h x) rfl rfl)

/-- Reversing a ranking twice recovers the original ranking. -/
lemma reverseRanking_involutive {k : ℕ} : Function.Involutive (@reverseRanking k) := by
  intro r
  ext a
  simp [reverseRanking]

/-- Reversing a ranking complements each pairwise comparison. -/
lemma rankingOutcome_reverseRanking {k : ℕ} (r : Ranking k) (p : AlternativePair k) :
    rankingOutcome (reverseRanking r) p = !(rankingOutcome r p) := by
  have hne : r p.val.1 ≠ r p.val.2 :=
    fun h => (ne_of_lt p.property) (r.injective h)
  simp only [rankingOutcome, reverseRanking, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  by_cases h : r p.val.1 < r p.val.2
  · simp [h, not_lt_of_ge h.le]
  · have hr : r p.val.2 < r p.val.1 := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [h, hr]

end MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
