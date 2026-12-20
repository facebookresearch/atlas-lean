/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.AgreementTest

/-!
# Tests for agreement tests for ensembles of local functions

Checks of `CSLibExt.Complexity.PCP.AgreementTest`, through its public characterizations with an
ordinary import:

* the restrictions of one global function form an ensemble that every agreement test accepts with
  probability `1` and that is `0`-close to global;
* the local functions on two disjoint faces agree vacuously;
* with faces of `0` vertices the only face is empty, so there is no agreement test;
* on the two edges `{0, 1}` and `{0, 2}` with the uniform weighting, the test that always draws
  this pair accepts with probability `0` the Boolean ensemble that labels every vertex of `{0, 2}`
  with `true` and every vertex of `{0, 1}` with `false`, since the edges share the vertex `0`.
-/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Cslib.Complexity.PCP

namespace AgreementTestTest

variable {K : Finset (Finset ℕ)} {d k : ℕ} {α : Type*}

/-- The restrictions of the global function `G` to the faces. -/
private def restrictions (G : ℕ → α) : LocalEnsemble K k α := ⟨fun _ v => G v.val⟩

example (T : AgreementTest K d k) (G : ℕ → α) : T.acceptanceProbability (restrictions G) = 1 := by
  rw [AgreementTest.acceptanceProbability_eq]
  have h : {p : facesOfCard K k × facesOfCard K k | (restrictions G).AgreesOn p.1 p.2} =
      Set.univ :=
    Set.eq_univ_of_forall fun p => (LocalEnsemble.agreesOn_iff _ p.1 p.2).2 fun _ _ _ => rfl
  rw [h, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), ENNReal.toReal_one]

example (T : AgreementTest K d k) (G : ℕ → α) : T.IsCloseToGlobal (restrictions G) 0 := by
  rw [AgreementTest.isCloseToGlobal_iff]
  refine ⟨G, ?_⟩
  have h : {s : facesOfCard K k | ∀ v (h : v ∈ s.val), (restrictions G).toFun s ⟨v, h⟩ = G v} =
      Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ => rfl
  rw [h, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), ENNReal.toReal_one,
    sub_zero]

example (f : LocalEnsemble K k α) (s₁ s₂ : facesOfCard K k) (h : Disjoint s₁.val s₂.val) :
    f.AgreesOn s₁ s₂ :=
  (LocalEnsemble.agreesOn_iff f s₁ s₂).2 fun _ h₁ h₂ => absurd h₂ (Finset.disjoint_left.mp h h₁)

example : IsEmpty (AgreementTest K d 0) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨p, hp⟩ := T.law.support_nonempty
  obtain ⟨v, hv⟩ := T.inter_nonempty p hp
  have hcard : p.1.val.card = 0 := (Finset.mem_filter.mp p.1.property).2
  rw [Finset.card_eq_zero.mp hcard] at hv
  simp at hv

/-- The two edges `{0, 1}` and `{0, 2}` with all their subsets. -/
private def vee : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {0, 1}, {0, 2}}

private theorem vee_closed : IsSimplicialComplex vee := by
  have key : ∀ σ ∈ vee, ∀ τ ∈ σ.powerset, τ ∈ vee := by decide
  exact isSimplicialComplex_iff.2 fun σ hσ τ hτ => key σ hσ τ (Finset.mem_powerset.2 hτ)

private def edge₁ : facesOfCard vee 2 := ⟨{0, 1}, by decide⟩
private def edge₂ : facesOfCard vee 2 := ⟨{0, 2}, by decide⟩

private theorem vee_covers (τ : Finset ℕ) (hτ : τ ∈ vee) :
    ∃ σ : facesOfCard vee 2, τ ⊆ σ.val := by
  have key : ∀ τ ∈ vee, τ ⊆ {0, 1} ∨ τ ⊆ {0, 2} := by decide
  rcases key τ hτ with h | h
  · exact ⟨edge₁, h⟩
  · exact ⟨edge₂, h⟩

/-- The test on the edges of `vee`, uniformly weighted, that always draws the pair of edges. -/
private noncomputable def edgePairTest : AgreementTest vee 1 2 where
  complex := PureWeightedComplex.uniform vee_closed vee_covers ⟨{0, 1}, by decide⟩
  rank_le := le_rfl
  law := PMF.pure (edge₁, edge₂)
  inter_nonempty p hp := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨0, by decide⟩

/-- The Boolean ensemble labelling every vertex of `{0, 2}` with `true` and every vertex of
`{0, 1}` with `false`. -/
private def clash : LocalEnsemble vee 2 Bool := ⟨fun s _ => decide (s.val = {0, 2})⟩

example : edgePairTest.acceptanceProbability clash = 0 := by
  rw [AgreementTest.acceptanceProbability_eq]
  have h : (edge₁, edge₂) ∉
      {p : facesOfCard vee 2 × facesOfCard vee 2 | clash.AgreesOn p.1 p.2} := fun h => by
    have := (LocalEnsemble.agreesOn_iff clash edge₁ edge₂).1 h 0 (by decide) (by decide)
    exact absurd this (by decide)
  change ((PMF.pure (edge₁, edge₂)).toOuterMeasure
    {p : facesOfCard vee 2 × facesOfCard vee 2 | clash.AgreesOn p.1 p.2}).toReal = 0
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right h, ENNReal.toReal_zero]

end AgreementTestTest
