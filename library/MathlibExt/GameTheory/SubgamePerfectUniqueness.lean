/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SubgamePerfectEquilibrium

/-!
# Uniqueness of the subgame-perfect equilibrium without continuation ties

In a finite perfect-information game tree (`PerfectInfoChanceGame`), backward induction gives a
pure profile that is a subgame-perfect equilibrium, and the subgame-perfect equilibria are exactly
the backward-induction profiles (`PerfectInfoChanceGame.isSubgamePerfect_iff_isBackwardInduction`).
When the procedure of backward induction never meets a tie, that is, when every
backward-induction profile chooses at every decision node an action strictly better for the node's
owner than every other action, two backward-induction profiles agree at every node, so the
subgame-perfect equilibrium is unique. On a tree without chance nodes this holds when no player
has the same payoff at two distinct leaves: the payoffs of two different actions at a node are
those of leaves in disjoint subtrees.

## Main results

* `PerfectInfoChanceGame.existsUnique_isSubgamePerfect_of_noContinuationTies`: existence of a
  pure subgame-perfect equilibrium by backward induction, its uniqueness when backward induction
  meets no tie, and the absence of ties when the tree has no chance nodes and no player has the
  same payoff at two distinct leaves.

## References

* M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004, Chapter 5
  (freely available from the author's site with the publisher's permission), Section 5.5, p. 170
  (when the procedure of backward induction selects a single action for the player who moves at
  the start of each subgame, the profile it selects is the unique subgame perfect equilibrium),
  Proposition 172.1 and Proposition 173.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace PerfectInfoChanceGame

universe u

variable {ι : Type u}

/-- **Strict backward-induction profile.** In a finite perfect-information game tree, whose
nodes are leaves with a payoff for each player, decision nodes, each owned by one player, and
chance nodes, a pure strategy profile $\sigma$ is a strict backward-induction profile when, at
every decision node, reached or not, the action chosen by $\sigma$ gives the node's owner a
strictly larger payoff than every other action, each action valued by the owner's expected payoff
from its subtree when play follows $\sigma$ there and each chance node draws its children with its
probabilities. Chance nodes impose no condition of their own.

Allowing chance nodes is introduced here; the page's trees have none.

Source: as stated on the repository page
`uniqueness-of-the-subgame-perfect-equilibrium-without-continuation-ties.md` in the folder
`extensive-form-and-sequence-form/perfect-information-refinements/` of
`graph/roadmap/GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/`, which credits
Martin J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004 (Section 5.5,
p. 170 and Proposition 172.1), and gives no full reference for it (not read; unverified). -/
def IsStrictBackwardInduction : (t : PerfectInfoChanceGame ι) → (∀ i, Strategy t i) → Prop
  | leaf _, _ => True
  | node j child, σ =>
      (∀ k, k ≠ (σ j).1 rfl →
          (child k).outcome (fun i => (σ i).2 k) j < (node j child).outcome σ j) ∧
        ∀ k, IsStrictBackwardInduction (child k) fun i => (σ i).2 k
  | chance _ child, σ => ∀ k, IsStrictBackwardInduction (child k) fun i => σ i k

-- A tree without chance nodes.
def HasNoChanceNodes : PerfectInfoChanceGame ι → Prop
  | leaf _ => True
  | node _ child => ∀ k, HasNoChanceNodes (child k)
  | chance _ _ => False

-- A tree without chance nodes in the sense of `PerfectInfoGame` has no chance nodes.
theorem hasNoChanceNodes_ofPerfectInfoGame (t : PerfectInfoGame ι) :
    HasNoChanceNodes (ofPerfectInfoGame t) := by
  induction t with
  | leaf payoff => trivial
  | node j child ih => exact ih

-- A strict backward-induction profile is a backward-induction profile.
theorem IsStrictBackwardInduction.isBackwardInduction {t : PerfectInfoChanceGame ι}
    {σ : ∀ i, Strategy t i} (h : IsStrictBackwardInduction t σ) : IsBackwardInduction t σ := by
  induction t with
  | leaf payoff => trivial
  | node j child ih =>
    refine ⟨fun k => ?_, fun k => ih k (h.2 k)⟩
    by_cases hk : k = (σ j).1 rfl
    · subst hk
      exact le_rfl
    · exact (h.1 k hk).le
  | chance law child ih => exact fun k => ih k (h k)

-- Every backward-induction profile is equal to a strict backward-induction profile.
theorem IsStrictBackwardInduction.eq_of_isBackwardInduction {t : PerfectInfoChanceGame ι}
    {σ τ : ∀ i, Strategy t i} (hσ : IsStrictBackwardInduction t σ)
    (hτ : IsBackwardInduction t τ) : τ = σ := by
  induction t with
  | leaf payoff =>
    funext i
    rfl
  | node j child ih =>
    have hsub : ∀ k, (fun i => (τ i).2 k) = fun i => (σ i).2 k :=
      fun k => ih k (hσ.2 k) (hτ.2 k)
    have hval : ∀ k, (child k).outcome (fun i => (τ i).2 k) j =
        (child k).outcome (fun i => (σ i).2 k) j := fun k => by rw [hsub k]
    have ha : (τ j).1 rfl = (σ j).1 rfl := by
      by_contra hne
      have h1 : (child ((σ j).1 rfl)).outcome (fun i => (σ i).2 ((σ j).1 rfl)) j ≤
          (child ((τ j).1 rfl)).outcome (fun i => (σ i).2 ((τ j).1 rfl)) j := by
        rw [← hval, ← hval]
        exact hτ.1 ((σ j).1 rfl)
      exact absurd h1 (not_le.2 (hσ.1 ((τ j).1 rfl) hne))
    funext i
    refine Prod.ext ?_ ?_
    · funext h
      subst h
      exact ha
    · funext k
      exact congrFun (hsub k) i
  | chance law child ih =>
    funext i
    funext k
    exact congrFun (ih k (hσ k) (hτ k)) i

-- On a tree without chance nodes, the payoff vector of every pure profile is that of a leaf.
theorem exists_subtree_eq_leaf_outcome {t : PerfectInfoChanceGame ι} (ht : HasNoChanceNodes t)
    (σ : ∀ i, Strategy t i) : ∃ u : Node t, u.subtree = leaf (t.outcome σ) := by
  induction t with
  | leaf payoff => exact ⟨.root, rfl⟩
  | node j child ih =>
    obtain ⟨u, hu⟩ := ih ((σ j).1 rfl) (ht _) fun i => (σ i).2 ((σ j).1 rfl)
    exact ⟨.underChoice _ u, hu⟩
  | chance law child ih => exact ht.elim

-- On a tree without chance nodes in which no player has the same payoff at two distinct leaves,
-- every backward-induction profile is a strict backward-induction profile.
theorem IsBackwardInduction.isStrictBackwardInduction {t : PerfectInfoChanceGame ι}
    (ht : HasNoChanceNodes t)
    (hpay : ∀ u v : Node t, u ≠ v → ∀ p q : ι → ℝ, u.subtree = leaf p → v.subtree = leaf q →
      ∀ j, p j ≠ q j)
    {σ : ∀ i, Strategy t i} (hσ : IsBackwardInduction t σ) : IsStrictBackwardInduction t σ := by
  induction t with
  | leaf payoff => trivial
  | node j child ih =>
    refine ⟨fun k hk => ?_, fun k => ih k (ht k) (fun u v huv p q hu hv => ?_) (hσ.2 k)⟩
    · obtain ⟨u, hu⟩ := exists_subtree_eq_leaf_outcome (ht k) fun i => (σ i).2 k
      obtain ⟨v, hv⟩ := exists_subtree_eq_leaf_outcome (ht ((σ j).1 rfl))
        fun i => (σ i).2 ((σ j).1 rfl)
      have hne : Node.underChoice (j := j) k u ≠ Node.underChoice ((σ j).1 rfl) v := by
        intro h
        cases h
        exact hk rfl
      exact lt_of_le_of_ne (hσ.1 k) (hpay _ _ hne _ _ hu hv j)
    · have hne : Node.underChoice (j := j) k u ≠ Node.underChoice k v := by
        intro h
        cases h
        exact huv rfl
      exact hpay _ _ hne p q hu hv
  | chance law child ih => exact ht.elim

/-- **Uniqueness of the subgame-perfect equilibrium without continuation ties.** Let `t` be a
finite perfect-information game tree with finitely many players `ι`, in which chance nodes are
allowed (`PerfectInfoChanceGame`).

1. Some pure profile `σ` is a backward-induction profile (`IsBackwardInduction`), a subgame-perfect
   equilibrium (`IsSubgamePerfect`) and a pure Nash equilibrium (`IsPureNash`) of the strategic form
   of `t`.
2. Suppose that the procedure of backward induction selects a single optimal action for the player
   who moves at the start of each subgame: every backward-induction profile chooses, at every
   decision node, reached or not, an action that gives the node's owner a strictly larger payoff
   than every other action, each action valued by the payoff of its subtree under the profile. Then
   some backward-induction profile `σ` is the unique pure subgame-perfect equilibrium of `t`: a pure
   profile `τ` is subgame perfect if and only if `τ = σ`.
3. If `t` has no chance nodes and no player has the same payoff at two distinct leaves of `t`, then
   the hypothesis of 2 holds.

Source: M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004, Chapter 5,
Section 5.5, Proposition 173.1 (statement 1) and p. 170 (statement 2, with Proposition 172.1), for
games without chance moves; the extension of statements 1 and 2 to chance nodes, and statement 3,
are added here. -/
theorem existsUnique_isSubgamePerfect_of_noContinuationTies [Fintype ι] [DecidableEq ι]
    (t : PerfectInfoChanceGame ι) :
    (∃ σ, IsBackwardInduction t σ ∧ IsSubgamePerfect t σ ∧
        _root_.IsPureNash (strategicForm t).cost σ) ∧
      ((∀ σ, IsBackwardInduction t σ → IsStrictBackwardInduction t σ) →
        ∃ σ, IsBackwardInduction t σ ∧ ∀ τ, IsSubgamePerfect t τ ↔ τ = σ) ∧
      (HasNoChanceNodes t →
        (∀ u v : Node t, u ≠ v → ∀ p q : ι → ℝ, u.subtree = leaf p → v.subtree = leaf q →
          ∀ j, p j ≠ q j) →
        ∀ σ, IsBackwardInduction t σ → IsStrictBackwardInduction t σ) := by
  refine ⟨?_, fun hties => ?_, fun ht hpay σ hσ => hσ.isStrictBackwardInduction ht hpay⟩
  · obtain ⟨σ, hσ, hspe⟩ := exists_isSubgamePerfect t
    exact ⟨σ, hσ, hspe, hspe.isPureNash⟩
  · obtain ⟨σ, hσ⟩ := exists_isBackwardInduction t
    refine ⟨σ, hσ, fun τ => ⟨fun hτ => ?_, fun h => h ▸ hσ.isSubgamePerfect⟩⟩
    exact (hties σ hσ).eq_of_isBackwardInduction hτ.isBackwardInduction

end PerfectInfoChanceGame

end MathlibExt.GameTheory
