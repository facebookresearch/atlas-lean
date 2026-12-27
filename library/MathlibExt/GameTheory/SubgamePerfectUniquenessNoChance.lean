/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SubgamePerfectUniqueness

public section

namespace MathlibExt.GameTheory.PerfectInfoGame

open PerfectInfoChanceGame

/-- In a finite perfect-information game tree without chance nodes and with finitely many players,
backward induction gives a pure profile that is both subgame perfect and a Nash equilibrium.
If every backward-induction profile gives the mover a unique optimal action at every decision node
using the continuation payoffs of that profile, the backward-induction profile is the unique pure
subgame-perfect equilibrium. This no-ties condition holds if each player has different payoffs
at every pair of distinct leaves. The profiles and payoffs are taken on the chance-free tree's
image under `ofPerfectInfoGame`.

Source: Martin J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004,
Chapter 5, Section 5.5, p. 170 and Propositions 172.1 and 173.1 (not read; unverified).
Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University
Press, 1995, Propositions 9.B.1 and 9.B.2 (not read; unverified). -/
theorem existsUnique_isSubgamePerfect_of_noContinuationTies {ι : Type*}
    [Fintype ι] [DecidableEq ι] (t : PerfectInfoGame ι) :
    let g := ofPerfectInfoGame t
    (∃ σ, IsBackwardInduction g σ ∧ IsSubgamePerfect g σ ∧
        _root_.IsPureNash (strategicForm g).cost σ) ∧
      ((∀ σ, IsBackwardInduction g σ → IsStrictBackwardInduction g σ) →
        ∃ σ, IsBackwardInduction g σ ∧ ∀ τ, IsSubgamePerfect g τ ↔ τ = σ) ∧
      ((∀ u v : Node g, u ≠ v → ∀ p q : ι → ℝ, u.subtree = .leaf p → v.subtree = .leaf q →
          ∀ j, p j ≠ q j) →
        ∀ σ, IsBackwardInduction g σ → IsStrictBackwardInduction g σ) :=
  let h := PerfectInfoChanceGame.existsUnique_isSubgamePerfect_of_noContinuationTies
    (ofPerfectInfoGame t)
  ⟨h.1, h.2.1, h.2.2 (hasNoChanceNodes_ofPerfectInfoGame t)⟩

end MathlibExt.GameTheory.PerfectInfoGame
