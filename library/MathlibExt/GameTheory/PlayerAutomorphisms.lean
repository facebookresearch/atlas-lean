/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SymmetricGame
public import MathlibExt.GameTheory.MixedNashSupport
import MathlibExt.GameTheory.MixedPayoffComputations

/-!
# Transitive player relabelings and the common-opponent payoff test

Permutations act on players, not on their actions. Only the permutations that preserve the
payoffs are used. There need not be a payoff-preserving transposition of a given pair.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.16, p. 97, asks for the implication from
transitive player automorphisms to the payoff symmetry of Definition 4.3.10, p. 85. That
implication and the transport of arbitrary independent mixtures and deviations are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.StrategicGame

open Convexity MixedNashExistence

variable {ι X : Type*}

/-- **Payoff-preserving player permutation.**
Let $G$ be a strategic game with player set $I$, one common pure action set $S$, and real
payoffs. For a permutation $\pi$ of $I$, move each player's action to that player's new index;
the relabeled profile is $s\circ\pi^{-1}$. The permutation is an automorphism if every pure
profile gives player $i$ the same payoff as player $\pi(i)$ receives after this relabeling.
Action labels do not change. Neither this rule nor its definition requires finiteness.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, defines the permutation condition in a game on $k$
players and asks about transitivity. The predicate for arbitrary player types is defined here. -/
def IsPlayerAutomorphism (G : StrategicGame ι fun _ => X) (π : Equiv.Perm ι) : Prop :=
  ∀ (i : ι) (s : ι → X), G.payoff (π i) (s ∘ π.symm) = G.payoff i s

variable {G : StrategicGame ι fun _ => X} {π : Equiv.Perm ι}
variable [Fintype ι] [DecidableEq ι] [Fintype X]

-- The product law needs only the specified player's payoff identity for this reindexing.
private theorem mixed_of_local (i : ι) (σ : ι → StdSimplex ℝ X)
    (h : ∀ s : ι → X, G.payoff (π i) (s ∘ π.symm) = G.payoff i s) :
    expectedPayoff G.payoff (σ ∘ π.symm) (π i) = expectedPayoff G.payoff σ i := by
  unfold expectedPayoff
  symm; apply Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl X)); intro s
  change (∏ j, (σ j).weights (s j)) * G.payoff i s =
    (∏ j, (σ (π.symm j)).weights (s (π.symm j))) * G.payoff (π i) (s ∘ π.symm)
  rw [h s, π.symm.prod_comp (fun j => (σ j).weights (s j))]

/-- **Testing a player automorphism on independent mixed profiles.**
Let $G$ have finitely many players, one common finite pure action set, and real payoffs.
A permutation $\pi$ of the players preserves all pure-profile payoffs exactly when the
following test holds for every profile of independent mixed actions and every player $i$:
move the lotteries to their new player indices, leaving each action label untouched; player
$\pi(i)$ then earns exactly the original expected payoff of $i$. The lotteries can differ.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, defines automorphisms at pure profiles and asks for a
consequence of transitivity. The equivalence for a single permutation on arbitrary independent
mixed profiles, including recovery of the pure condition, is proved here. -/
theorem isPlayerAutomorphism_iff_mixed : G.IsPlayerAutomorphism π ↔
    ∀ (σ : ι → StdSimplex ℝ X) (i : ι),
      expectedPayoff G.payoff (σ ∘ π.symm) (π i) = expectedPayoff G.payoff σ i := by
  refine ⟨fun h σ i => mixed_of_local i σ (h i), ?_⟩
  intro h i s
  have he := h (fun j => StdSimplex.single (s j)) i
  change expectedPayoff G.payoff (fun j => StdSimplex.single ((s ∘ π.symm) j)) (π i) = _ at he
  simpa only [expectedPayoff_single] using he

/-- **Unilateral mixed deviations commute with a player automorphism.**
In a finite real-payoff game with a common finite action set, let $\pi$ preserve every pure
payoff under player relabeling, $i$ be a player and $\sigma$ an independent mixed profile.
Replacing $i$'s lottery by any lottery $y$ gives exactly the same expected return to $i$
as replacing $\pi(i)$'s lottery by $y$ in the relabeled profile gives to $\pi(i)$. All other
players keep their respective lotteries; the move transports players, not actions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, asks about a common pure action against identically
mixing opponents under transitivity. This identity for a single automorphism, heterogeneous
opponent lotteries and arbitrary mixed deviations is proved here. -/
theorem IsPlayerAutomorphism.deviation_payoff (h : G.IsPlayerAutomorphism π)
    (σ : ι → StdSimplex ℝ X) (i : ι) (y : StdSimplex ℝ X) :
    expectedPayoff G.payoff (Function.update (σ ∘ π.symm) (π i) y) (π i) =
      expectedPayoff G.payoff (Function.update σ i y) i := by
  have eq := (isPlayerAutomorphism_iff_mixed.mp h) (Function.update σ i y) i
  simpa only [Function.update_comp_equiv, Equiv.symm_symm] using eq

/-- **Best replies and Nash equilibria under a single player relabeling.**
In a finite real-payoff game with a common finite action set and independent mixed profile
$\sigma$, let $\pi$ be a pure-payoff-preserving permutation of players. For any player $i$,
a candidate mixed action is a best reply to $i$'s opponents exactly when that same lottery
is a best reply for $\pi(i)$ after relabeling the whole profile. Best replies compare against
all mixed alternatives, including ties. Moreover the relabeled profile is Nash exactly when
the original is Nash. There is no transitivity assumption here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, gives the pure-payoff automorphism condition and asks
about symmetry in the sense of Definition 4.3.10. The best-reply and Nash equivalences for
arbitrary profiles are proved here. -/
theorem IsPlayerAutomorphism.best_replies_and_nash (h : G.IsPlayerAutomorphism π)
    (σ : ι → StdSimplex ℝ X) :
    (∀ (i : ι) (y : StdSimplex ℝ X),
      (∀ z, expectedPayoff G.payoff (Function.update (σ ∘ π.symm) (π i) z) (π i) ≤
        expectedPayoff G.payoff (Function.update (σ ∘ π.symm) (π i) y) (π i)) ↔
      ∀ z, expectedPayoff G.payoff (Function.update σ i z) i ≤
        expectedPayoff G.payoff (Function.update σ i y) i) ∧
    (IsMixedNash G.payoff (σ ∘ π.symm) ↔ IsMixedNash G.payoff σ) := by
  constructor
  · intro i y; simp only [h.deviation_payoff]
  · constructor
    · intro H i y; have he := H (π i) y
      rwa [h.deviation_payoff, isPlayerAutomorphism_iff_mixed.mp h] at he
    · intro H j y; obtain ⟨i, rfl⟩ := π.surjective j
      rw [h.deviation_payoff, isPlayerAutomorphism_iff_mixed.mp h]; exact H i y

/-- **Transitive player automorphisms imply common-opponent payoff symmetry.**
Consider a finite game with real payoffs and a common finite pure action set. Suppose that
for every ordered pair of players $i,j$ some permutation sending $i$ to $j$ preserves all
players' payoffs at all pure profiles. For any pure action $a$ and any lottery $x$ on actions,
the return to $i$ from playing $a$ when each opponent independently uses $x$ equals the
corresponding return to $j$ from playing $a$ against opponents using $x$. It suffices that
the payoff-preserving permutations act transitively; not every permutation need preserve payoffs.
The conclusion is vacuous for an empty player set.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 4.3.10, p. 85, defines symmetry using one pure
action against a common opponent lottery. Exercise 4.16, p. 97, asks to deduce that equality
from transitive player automorphisms. The implication is proved here. -/
theorem common_opponents_of_transitive
    (trans : ∀ i j : ι, ∃ π : Equiv.Perm ι, G.IsPlayerAutomorphism π ∧ π i = j)
    (i j : ι) (a : X) (x : StdSimplex ℝ X) :
    pureExpectedPayoff G.payoff (fun _ => x) i a =
      pureExpectedPayoff G.payoff (fun _ => x) j a := by
  obtain ⟨e, h, rfl⟩ := trans i j
  exact (h.deviation_payoff (fun _ => x) i (.single a)).symm

/-- **One player's deviations test a common mixed profile under transitivity.**
Let a real-payoff game have a finite player set, a common finite action set and a
payoff-preserving player permutation between every ordered pair of players. Fix a player $k$
and an action lottery $x$. The profile where all players independently use $x$ is a symmetric
mixed Nash equilibrium exactly when $k$ does not profit from any unilateral mixed deviation.
Fixing $k$ requires a nonempty player set. No action permutation is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, asks for the common-opponent payoff equality under
transitivity, as defined on p. 85. This single-player Nash test under that hypothesis is proved
here, not an equilibrium existence assertion. -/
theorem symmetricNash_const_iff_of_transitive
    (trans : ∀ i j : ι, ∃ π : Equiv.Perm ι, G.IsPlayerAutomorphism π ∧ π i = j)
    (k : ι) (x : StdSimplex ℝ X) : G.IsSymmetricMixedNash (fun _ => x) ↔
    ∀ y : StdSimplex ℝ X, expectedPayoff G.payoff (Function.update (fun _ => x) k y) k ≤
      expectedPayoff G.payoff (fun _ => x) k := by
  refine ⟨fun h => h.2 k, fun h => ⟨fun _ _ => rfl, ?_⟩⟩
  intro i y; obtain ⟨e, he, rfl⟩ := trans k i
  have hd := he.deviation_payoff (fun _ => x) k y
  have hx := (isPlayerAutomorphism_iff_mixed.mp he) (fun _ => x) k
  exact hd.trans_le ((h y).trans_eq hx.symm)

private def successorGame : StrategicGame (Fin 3) fun _ => Bool where
  payoff i s := if s i = s (i + 1) then 2 else -1
  strategy_nonempty _ := inferInstance

private theorem rotation (d : Fin 3) : successorGame.IsPlayerAutomorphism (Equiv.addRight d) := by
  intro i s
  simp only [successorGame, Function.comp_apply, Equiv.coe_addRight, Equiv.addRight_symm_apply]
  simp only [show i + d + -d = i by abel, show i + d + 1 + -d = i + 1 by abel]

/-- **A transitive game need not admit every player permutation.**
There is a three-player strategic game with two actions per player and real payoffs in which
payoff-preserving permutations can move any specified player to any other. Nevertheless some
permutation changes a player's payoff after the actions are relabeled. The transitive hypothesis
does not mean invariance under every exchange of two players.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.16, p. 97, asks about transitive automorphisms and Definition
4.3.10. It does not ask for this separation. The three-player example and strict distinction
from invariance under all permutations are proved here. -/
theorem exists_transitive_not_playerSymmetric :
    ∃ G : StrategicGame (Fin 3) (fun _ => Bool),
      (∀ i j : Fin 3, ∃ π : Equiv.Perm (Fin 3), G.IsPlayerAutomorphism π ∧ π i = j) ∧
      ¬ G.IsPlayerSymmetric := by
  refine ⟨successorGame, fun i j => ⟨Equiv.addRight (j - i), rotation _, ?_⟩, ?_⟩
  · change i + (j - i) = j; abel
  · intro H
    let s : Fin 3 → Bool := fun j => decide (j ≠ 2)
    have wrong := H (Equiv.swap 1 2) s 0
    norm_num [successorGame, s, Function.comp_apply, Equiv.swap_apply_def] at wrong

end MathlibExt.GameTheory.StrategicGame
