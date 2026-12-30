/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.IteratedStrictDeletion
public import MathlibExt.GameTheory.MixedNashRationalizability
import Mathlib.Tactic

/-!
# Iterated strict deletion preserves every mixed Nash equilibrium

Iterated deletion of strictly dominated strategies removes, round after round, the strategies that a
mixture of the surviving strategies of their player beats against all surviving strategies of the
others. In a strategic game with finitely many players, nonempty finite strategy sets and real
payoffs it stops at a limit $R^\infty$ (`strictDeletionLimit`). This module shows that the deletion
loses no mixed Nash equilibrium: every mixed Nash equilibrium is supported in $R^\infty$, and a
mixed profile supported in $R^\infty$ is a mixed Nash equilibrium of the game exactly when it is one
of the game restricted to $R^\infty$.

* `restrict`, `extendMixed`: the game restricted to sets $R_j$ of strategies, and a mixed profile
  of the restriction seen in the whole game.
* `mixedSupport_le_strictDeletionLimit`: every mixed Nash equilibrium is supported in $R^\infty$.
* `exists_extendMixed_eq`: a mixed profile supported in the sets $R_j$ is the extension of a mixed
  profile of the restriction.
* `isMixedNash_extendMixed_iff`: for a mixed profile of the restriction to $R^\infty$, its
  extension is a mixed Nash equilibrium of the game exactly when it is one of the restriction.
* `isMixedNash_iff_restrict_strictDeletionLimit`: the three statements together.
* `expectedPayoff_restrict`, `exists_mem_strictDeletionLimit_le`: the expected payoffs of a
  restriction, and a best strategy of the limit against opponents supported in the limit.

**Reading.** To find the mixed Nash equilibria of a finite game one may first delete strictly
dominated strategies, round after round, and solve the smaller game: its equilibria are exactly
those of the whole game. Weakly dominated strategies are not treated.

## References

* Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical
  Foundations*, Cambridge University Press (2009).
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity Finset MixedNashExistence FiniteRationalizability

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- **In a finite game, every mixed Nash equilibrium is supported in the iterated-deletion limit.**
In a strategic game $G$ with finitely many players $i$, nonempty finite strategy sets $S_i$ and real
payoffs $u_i$, let $R^\infty$ be the limit of iterated deletion of strictly dominated strategies.
Then every strategy that a mixed Nash equilibrium of $G$ plays with positive probability lies in
$R^\infty$. It is a case of the fact that no action of a mixed Nash equilibrium is deleted along a
legal schedule of strict deletion.

Source: in substance, Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic,
Game-Theoretic, and Logical Foundations*, Cambridge University Press (2009). -/
theorem mixedSupport_le_strictDeletionLimit (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) :
    mixedSupport σ ≤ G.strictDeletionLimit :=
  fun _ _ ha => G.mem_of_reflTransGen_of_isMixedNash h (G.reflTransGen_strictDeletionRound _) ha

/-- **In a finite game, against opponents supported in the iterated-deletion limit, the best
strategies include one of the limit.** In a strategic game $G$ with finitely many players $i$,
nonempty finite strategy sets $S_i$ and real payoffs $u_i$, let $R^\infty$ be the limit of iterated
deletion of strictly dominated strategies, and let $\sigma$ be a mixed profile whose strategies of
positive weight lie in $R^\infty$. Then for every player $i$ and every strategy $a$ of $i$ some
$b \in R^\infty_i$ earns at least as much as $a$ against the other players' strategies in $\sigma$.
Indeed a best reply among the strategies that survive the deletion is a best reply among all.

Source: derived here. -/
theorem exists_mem_strictDeletionLimit_le (G : StrategicGame ι S) {σ : ∀ j, StdSimplex ℝ (S j)}
    (hσ : mixedSupport σ ≤ G.strictDeletionLimit) (i : ι) (a : S i) :
    ∃ b ∈ G.strictDeletionLimit i, G.beliefPayoff i (productBelief σ i) a ≤
      G.beliefPayoff i (productBelief σ i) b := by
  obtain ⟨b, hb, hmax⟩ := Set.exists_max_image (G.strictDeletionLimit i)
    (G.beliefPayoff i (productBelief σ i)) (Set.toFinite _) (G.strictDeletionRound_nonempty _ i)
  exact ⟨b, hb, G.isBestResponseToBelief_of_reflTransGen (G.reflTransGen_strictDeletionRound _)
    (fun τ hτ j => hσ j.1 (isBeliefWithin_productBelief σ i τ hτ j)) hmax a (Set.mem_univ a)⟩

/-! ### The restricted game -/

/-- **Restriction of a game.** For a strategic game with players $i$ and strategy sets $S_i$, and
nonempty sets $R_j \subseteq S_j$, the game with the strategy sets $R_j$ and the same payoffs: a
profile of strategies in the sets $R_j$ pays each player what it pays in the original game.

Source: introduced here. -/
def restrict (G : StrategicGame ι S) (R : ∀ j, Set (S j)) (hR : ∀ j, (R j).Nonempty) :
    StrategicGame ι fun j => R j where
  payoff i s := G.payoff i fun j => (s j : S j)
  strategy_nonempty j := (hR j).to_subtype

/-- **A mixed profile of a restriction, seen in the whole game.** For sets $R_j \subseteq S_j$ and a
mixed strategy of each player $j$ on $R_j$, the mixed strategy on $S_j$ with the same weights on
$R_j$ and the weight $0$ outside $R_j$.

Source: introduced here. -/
noncomputable def extendMixed {R : ∀ j, Set (S j)} (σ : ∀ j, StdSimplex ℝ (R j)) :
    ∀ j, StdSimplex ℝ (S j) :=
  fun j => (σ j).map Subtype.val

omit [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)] in
/-- **A mixed strategy of a restriction keeps its weights on the restricted set.** For sets
$R_j \subseteq S_j$, a mixed profile $\sigma$ of the restriction to the sets $R_j$, a player $j$ and
$b \in R_j$, the extended mixed strategy of $j$ gives $b$ the weight that $\sigma_j$ gives it.

Source: derived here. -/
theorem extendMixed_weights_val {R : ∀ j, Set (S j)} (σ : ∀ j, StdSimplex ℝ (R j)) (j : ι)
    (b : R j) : (extendMixed σ j).weights b = (σ j).weights b := by
  simp [extendMixed, Subtype.val_injective]

omit [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)] in
/-- **A mixed strategy of a restriction, seen in the whole game, has weight $0$ outside the
restricted set.** For sets $R_j \subseteq S_j$, a mixed profile of the restriction to the sets
$R_j$, a player $j$ and $b \notin R_j$, the extended mixed strategy of $j$ gives $b$ the weight $0$.

Source: derived here. -/
theorem extendMixed_weights_of_notMem {R : ∀ j, Set (S j)} (σ : ∀ j, StdSimplex ℝ (R j))
    {j : ι} {b : S j} (hb : b ∉ R j) : (extendMixed σ j).weights b = 0 := by
  simp only [extendMixed, StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hb)

omit [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)] in
/-- **The extension of a mixed profile of a restriction is supported in the restricted sets.** For
sets $R_j \subseteq S_j$ and a mixed profile of the restriction to the sets $R_j$, every strategy of
positive weight in the extended profile lies in its set $R_j$.

Source: derived here. -/
theorem mixedSupport_extendMixed_le {R : ∀ j, Set (S j)} (σ : ∀ j, StdSimplex ℝ (R j)) :
    mixedSupport (extendMixed σ) ≤ R := fun j b hb => by
  by_contra h
  exact hb (extendMixed_weights_of_notMem σ h)

omit [Fintype ι] [∀ j, Fintype (S j)] in
/-- **Changing the strategy of one player commutes with the extension.** For sets
$R_j \subseteq S_j$, a mixed profile $\sigma$ of the restriction to the sets $R_j$, a player $i$ and
a mixed strategy $\tau$ of $i$ on $R_i$, the extension of $\sigma$ with $\sigma_i$ replaced by
$\tau$ is the extension of $\sigma$ with its strategy of $i$ replaced by $\tau$ seen on $S_i$. It is
Mathlib's lemma on the update of a family under a map of each coordinate.

Source: derived here. -/
theorem extendMixed_update {R : ∀ j, Set (S j)} (σ : ∀ j, StdSimplex ℝ (R j)) (i : ι)
    (τ : StdSimplex ℝ (R i)) :
    extendMixed (Function.update σ i τ) =
      Function.update (extendMixed σ) i (τ.map Subtype.val) := by
  exact Pi.map_update (f := fun j => StdSimplex.map (R := ℝ) (Subtype.val : R j → S j)) σ i τ

omit [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)] in
/-- **A mixed profile supported in the sets $R_j$ is the extension of a mixed profile of the
restriction.** For sets $S_j$, sets $R_j \subseteq S_j$ and a mixed profile $\sigma$ whose
strategies of positive weight lie in the sets $R_j$, some mixed profile of the restriction to the
sets $R_j$ extends to $\sigma$. For each player it is Mathlib's description of the range of the map
of a simplex.

Source: derived here. -/
theorem exists_extendMixed_eq {R : ∀ j, Set (S j)} {σ : ∀ j, StdSimplex ℝ (S j)}
    (hσ : mixedSupport σ ≤ R) : ∃ σ' : ∀ j, StdSimplex ℝ (R j), extendMixed σ' = σ := by
  let f : ∀ j, StdSimplex ℝ (R j) → StdSimplex ℝ (S j) := fun _ => StdSimplex.map Subtype.val
  change σ ∈ Set.range (Pi.map f)
  rw [Set.range_piMap]
  intro j _
  apply (StdSimplex.mem_range_map_iff (Subtype.val : R j → S j) (σ j)).2
  intro b hb
  by_contra hne
  exact hb ⟨⟨b, hσ j hne⟩, rfl⟩

/-- **The expected payoffs of a restriction are those of the extended profile.** In a strategic game
$G$ with finitely many players $i$, nonempty finite strategy sets $S_i$ and real payoffs $u_i$, let
$R_j \subseteq S_j$ be nonempty. For every mixed profile $\sigma$ of the restriction to the sets
$R_j$ and every player $i$, the expected payoff of $i$ in the restriction at $\sigma$ equals its
expected payoff in $G$ at the extension of $\sigma$.

Source: derived here. -/
theorem expectedPayoff_restrict (G : StrategicGame ι S) {R : ∀ j, Set (S j)}
    (hR : ∀ j, (R j).Nonempty) [∀ j, Fintype (R j)] (σ : ∀ j, StdSimplex ℝ (R j)) (i : ι) :
    expectedPayoff (G.restrict R hR).payoff σ i = expectedPayoff G.payoff (extendMixed σ) i := by
  classical
  let e : (∀ j, R j) ↪ (∀ j, S j) := ⟨fun a j => (a j : S j), fun a b h => funext fun j =>
    Subtype.val_injective (congrFun h j)⟩
  unfold expectedPayoff
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change ((∏ x, (σ x).weights (a x)) * G.payoff i fun j => ↑(a j)) =
      (∏ x, (extendMixed σ x).weights (a x : S x)) * G.payoff i fun j => ↑(a j)
    simp only [extendMixed_weights_val]
  · intro b _ hb
    have : ∃ j, b j ∉ R j := by
      by_contra hall
      push Not at hall
      exact hb (Finset.mem_map.2 ⟨fun j => ⟨b j, hall j⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (extendMixed_weights_of_notMem σ hj), zero_mul]

/-- **In a finite game, every player keeps a strategy in the iterated-deletion limit.** In a
strategic game $G$ with finitely many players $i$, nonempty finite strategy sets $S_i$ and real
payoffs $u_i$, the limit $R^\infty_j$ of iterated deletion of strictly dominated strategies is
nonempty for every player $j$.

Source: derived here, from the same fact for each round. -/
theorem strictDeletionLimit_nonempty (G : StrategicGame ι S) (j : ι) :
    (G.strictDeletionLimit j).Nonempty :=
  G.strictDeletionRound_nonempty _ j

/-- **In a finite game, a mixed profile supported in the iterated-deletion limit is a Nash
equilibrium exactly when it is one of the game restricted to the limit.** In a strategic game $G$
with finitely many players $i$, nonempty finite strategy sets $S_i$ and real payoffs $u_i$, let
$R^\infty$ be the limit of iterated deletion of strictly dominated strategies. Then for every mixed
profile $\sigma$ of the restriction of $G$ to $R^\infty$, its extension is a mixed Nash equilibrium
of $G$ if and only if $\sigma$ is a mixed Nash equilibrium of the restriction.

Source: in substance, Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic,
Game-Theoretic, and Logical Foundations*, Cambridge University Press (2009). -/
theorem isMixedNash_extendMixed_iff (G : StrategicGame ι S)
    [∀ j, Fintype (G.strictDeletionLimit j)] (σ : ∀ j, StdSimplex ℝ (G.strictDeletionLimit j)) :
    IsMixedNash G.payoff (extendMixed σ) ↔
      IsMixedNash (G.restrict G.strictDeletionLimit G.strictDeletionLimit_nonempty).payoff σ := by
  constructor
  · intro h i τ
    rw [expectedPayoff_restrict, expectedPayoff_restrict, extendMixed_update]
    exact h i _
  · intro h
    refine (isMixedNash_iff_forall_pureExpectedPayoff_le G.payoff _).2 fun i a => ?_
    obtain ⟨b, hb, hab⟩ := G.exists_mem_strictDeletionLimit_le (mixedSupport_extendMixed_le σ) i a
    rw [← pureExpectedPayoff_eq_beliefPayoff, ← pureExpectedPayoff_eq_beliefPayoff] at hab
    refine hab.trans ?_
    have e : pureExpectedPayoff G.payoff (extendMixed σ) i b =
        expectedPayoff (G.restrict G.strictDeletionLimit G.strictDeletionLimit_nonempty).payoff
          (Function.update σ i (StdSimplex.single ⟨b, hb⟩)) i := by
      rw [expectedPayoff_restrict, extendMixed_update, StdSimplex.map_single]
      rfl
    rw [e, ← expectedPayoff_restrict G G.strictDeletionLimit_nonempty σ i]
    exact h i _

/-- **In a finite game, iterated strict deletion preserves every mixed Nash equilibrium.** In a
strategic game $G$ with finitely many players $i$, nonempty finite strategy sets $S_i$ and real
payoffs $u_i$, let $R^\infty$ be the limit of iterated deletion of strictly dominated strategies.
Then every mixed Nash equilibrium of $G$ is supported in $R^\infty$; every mixed profile supported
in $R^\infty$ is the extension of a mixed profile of the restriction of $G$ to $R^\infty$; and the
extension of a mixed profile of the restriction is a mixed Nash equilibrium of $G$ if and only if
the profile is a mixed Nash equilibrium of the restriction.

Source: in substance, Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic,
Game-Theoretic, and Logical Foundations*, Cambridge University Press (2009). -/
theorem isMixedNash_iff_restrict_strictDeletionLimit (G : StrategicGame ι S)
    [∀ j, Fintype (G.strictDeletionLimit j)] :
    (∀ σ : ∀ j, StdSimplex ℝ (S j), IsMixedNash G.payoff σ →
      mixedSupport σ ≤ G.strictDeletionLimit) ∧
    (∀ σ : ∀ j, StdSimplex ℝ (S j), mixedSupport σ ≤ G.strictDeletionLimit →
      ∃ σ' : ∀ j, StdSimplex ℝ (G.strictDeletionLimit j), extendMixed σ' = σ) ∧
    ∀ σ' : ∀ j, StdSimplex ℝ (G.strictDeletionLimit j), IsMixedNash G.payoff (extendMixed σ') ↔
      IsMixedNash (G.restrict G.strictDeletionLimit G.strictDeletionLimit_nonempty).payoff σ' :=
  ⟨fun _ h => G.mixedSupport_le_strictDeletionLimit h, fun _ h => exists_extendMixed_eq h,
    G.isMixedNash_extendMixed_iff⟩

end StrategicGame

end MathlibExt.GameTheory
