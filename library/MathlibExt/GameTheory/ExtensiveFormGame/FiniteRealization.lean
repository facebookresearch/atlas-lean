/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame
public import MathlibExt.GameTheory.BackwardInduction
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGameWanted

universe u v w

/-- A rooted game tree with players `ι`: a leaf carries a real payoff for each player; a chance
node draws one of its `n + 1` children from a probability mass function; a decision node is
labelled by a player `i` and an information set `h : H i` and has one child for each choice in
`C i h`. It is finite when every choice type is finite. -/
inductive GameTree (ι : Type u) (H : ι → Type v) (C : ∀ i, H i → Type w) where
  | leaf (payoff : ι → ℝ) : GameTree ι H C
  | chance {n : ℕ} (law : PMF (Fin (n + 1)))
      (child : Fin (n + 1) → GameTree ι H C) : GameTree ι H C
  | decision (i : ι) (h : H i) (child : C i h → GameTree ι H C) : GameTree ι H C

/-- Structural occurrence of an information set, regardless of chance probabilities. -/
inductive Occurs {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w} :
    GameTree ι H C → (i : ι) → H i → Prop where
  | here (i : ι) (h : H i) (child : C i h → GameTree ι H C) :
      Occurs (.decision i h child) i h
  | chance {n : ℕ} (law : PMF (Fin (n + 1)))
      (child : Fin (n + 1) → GameTree ι H C) (a : Fin (n + 1)) {i : ι} {h : H i}
      (below : Occurs (child a) i h) : Occurs (.chance law child) i h
  | decision (j : ι) (k : H j) (child : C j k → GameTree ι H C) (a : C j k)
      {i : ι} {h : H i} (below : Occurs (child a) i h) :
      Occurs (.decision j k child) i h

/-- Every information set labels at least one decision node of the whole tree. -/
def WellFormed {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w}
    (t : GameTree ι H C) : Prop :=
  ∀ i (h : H i), Occurs t i h

/-- An extensive-form game has no unused information-set labels. -/
structure Game (ι : Type u) (H : ι → Type v) (C : ∀ i, H i → Type w) where
  tree : GameTree ι H C
  wellFormed : WellFormed tree

/-- Terminal histories retain the branch choices, even when terminal payoffs coincide. -/
def Leaf {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w} :
    GameTree ι H C → Type w
  | .leaf _ => PUnit
  | .chance _ child => Σ a, Leaf (child a)
  | .decision _ _ child => Σ a, Leaf (child a)

/-- Finite branching gives finitely many terminal histories. -/
noncomputable instance instFintypeLeaf {ι : Type u} {H : ι → Type v}
    {C : ∀ i, H i → Type w} [∀ i h, Fintype (C i h)] (t : GameTree ι H C) :
    Fintype (Leaf t) := by
  induction t with
  | leaf _ => exact inferInstanceAs (Fintype PUnit)
  | chance _ child ih =>
    let _ : ∀ a, Fintype (Leaf (child a)) := ih
    exact inferInstanceAs (Fintype (Σ a, Leaf (child a)))
  | decision i h child ih =>
    let _ : ∀ a, Fintype (Leaf (child a)) := ih
    exact inferInstanceAs (Fintype (Σ a : C i h, Leaf (child a)))

/-- The payoff vector at a terminal history. -/
def leafPayoff {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w} :
    (t : GameTree ι H C) → Leaf t → ι → ℝ
  | .leaf payoff, _ => payoff
  | .chance _ child, l => leafPayoff (child l.1) l.2
  | .decision _ _ child, l => leafPayoff (child l.1) l.2

/-- A pure strategy specifies one choice at every information set of the player. -/
abbrev PureStrategy {ι : Type u} {H : ι → Type v} (C : ∀ i, H i → Type w) (i : ι) :=
  ∀ h : H i, C i h

/-- A mixed strategy randomizes over complete pure strategies. -/
abbrev MixedStrategy {ι : Type u} {H : ι → Type v} (C : ∀ i, H i → Type w) (i : ι) :=
  PMF (PureStrategy C i)

/-- A behavior strategy specifies a local choice distribution at every information set. -/
abbrev BehaviorStrategy {ι : Type u} {H : ι → Type v} (C : ∀ i, H i → Type w) (i : ι) :=
  ∀ h : H i, PMF (C i h)

/-- Independent randomization over each player's complete pure strategy. -/
noncomputable def mixedProfileDistribution {ι : Type u} {H : ι → Type v}
    {C : ∀ i, H i → Type w} [Fintype ι] [∀ i, Fintype (H i)]
    [∀ i h, Fintype (C i h)] (σ : ∀ i, MixedStrategy C i) :
    PMF (∀ i, PureStrategy C i) := ExtensiveFormGame.mixedProfileDistribution σ

/-- Expected payoff under any of the terminal-history distributions. -/
noncomputable def expectedPayoff {ι : Type u} {H : ι → Type v}
    {C : ∀ i, H i → Type w} [∀ i h, Fintype (C i h)]
    (t : GameTree ι H C) (law : PMF (Leaf t)) (i : ι) : ℝ :=
  ∑ l, (law l).toReal * leafPayoff t l i

/-- A chance-free tree and pure profile represented by the existing perfect-information
tree and profile, with action names transported by an equivalence. -/
inductive CompatibleProfile {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w}
    (σ : ∀ i, PureStrategy C i) :
    (t : GameTree ι H C) → {p : PerfectInfoGame ι} → PerfectInfoGame.Profile p → Prop where
  | leaf (payoff : ι → ℝ) :
      CompatibleProfile σ (.leaf payoff) (PerfectInfoGame.Profile.leaf payoff)
  | decision {i : ι} {h : H i} {n : ℕ} (child : C i h → GameTree ι H C)
      (next : Fin (n + 1) → PerfectInfoGame ι) (e : C i h ≃ Fin (n + 1))
      (a : Fin (n + 1)) (sub : ∀ k, PerfectInfoGame.Profile (next k))
      (choice : e (σ i h) = a)
      (below : ∀ c, CompatibleProfile σ (child c) (sub (e c))) :
      CompatibleProfile σ (.decision i h child) (PerfectInfoGame.Profile.node i next a sub)

/-- Behavior semantics on raw game trees: a map sending each tree and behavior profile to a
probability distribution on its terminal histories. At a leaf it is the point mass. At a chance
node, chance draws a child from its law; at a decision node, the acting player draws a choice
from their behavior strategy at that information set. Play then continues in the chosen child.
It applies to raw subtrees, which may omit global labels. -/
structure TreeSemantics (ι : Type u) (H : ι → Type v) (C : ∀ i, H i → Type w) where
  behaviorDistribution : (t : GameTree ι H C) → (∀ i, BehaviorStrategy C i) → PMF (Leaf t)
  behavior_leaf : ∀ payoff σ,
    behaviorDistribution (.leaf payoff) σ = PMF.pure PUnit.unit
  behavior_chance : ∀ {n : ℕ} (law : PMF (Fin (n + 1)))
    (child : Fin (n + 1) → GameTree ι H C) σ,
    behaviorDistribution (.chance law child) σ =
      law.bind (fun a => (behaviorDistribution (child a) σ).map (Sigma.mk a))
  behavior_decision : ∀ i (h : H i) (child : C i h → GameTree ι H C) σ,
    behaviorDistribution (.decision i h child) σ =
      (σ i h).bind (fun a => (behaviorDistribution (child a) σ).map (Sigma.mk a))

/-- Realization maps for well-formed games with finitely many players, information sets and
choices, and nonempty choice types. They give the terminal-history distributions of behavior
profiles (the tree semantics), of pure profiles (behavior play with point masses) and of mixed
profiles (independent draws of pure strategies, then pure play). They also give a strategic form
on pure strategies, whose payoffs are the expected payoffs of pure play, and agreement with the
outcome of every compatible chance-free perfect-information profile. -/
structure Realization (ι : Type u) (H : ι → Type v) (C : ∀ i, H i → Type w)
    [Fintype ι] [∀ i, Fintype (H i)] [∀ i h, Fintype (C i h)]
    [∀ i h, Nonempty (C i h)] where
  treeSemantics : TreeSemantics ι H C
  behaviorDistribution : (g : Game ι H C) → (∀ i, BehaviorStrategy C i) → PMF (Leaf g.tree)
  behavior_eq : ∀ g σ,
    behaviorDistribution g σ = treeSemantics.behaviorDistribution g.tree σ
  pureDistribution : (g : Game ι H C) → (∀ i, PureStrategy C i) → PMF (Leaf g.tree)
  pure_eq : ∀ g σ,
    pureDistribution g σ = behaviorDistribution g (fun i h => PMF.pure (σ i h))
  mixedDistribution : (g : Game ι H C) → (∀ i, MixedStrategy C i) → PMF (Leaf g.tree)
  mixed_eq : ∀ g σ,
    mixedDistribution g σ = (mixedProfileDistribution σ).bind (pureDistribution g)
  toStrategicGame : Game ι H C → StrategicGame ι (PureStrategy C)
  strategic_payoff : ∀ g i σ,
    (toStrategicGame g).payoff i σ = expectedPayoff g.tree (pureDistribution g σ) i
  perfectInfo_agreement : ∀ g σ {p : PerfectInfoGame ι} (τ : PerfectInfoGame.Profile p),
    CompatibleProfile σ g.tree τ →
      (pureDistribution g σ).map (leafPayoff g.tree) = PMF.pure τ.outcome

private noncomputable def play {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w}
    (σ : ∀ i, BehaviorStrategy C i) : (t : GameTree ι H C) → PMF (Leaf t)
  | .leaf _ => PMF.pure PUnit.unit
  | .chance law child => law.bind fun a => (play σ (child a)).map (Sigma.mk a)
  | .decision i h child => (σ i h).bind fun a => (play σ (child a)).map (Sigma.mk a)

private theorem compatible_payoff {ι : Type u} {H : ι → Type v} {C : ∀ i, H i → Type w}
    {σ : ∀ i, PureStrategy C i} {t : GameTree ι H C} {p : PerfectInfoGame ι}
    {τ : PerfectInfoGame.Profile p} (hτ : CompatibleProfile σ t τ) :
    (play (fun i h => PMF.pure (σ i h)) t).map (leafPayoff t) = PMF.pure τ.outcome := by
  induction hτ with
  | leaf v => exact PMF.pure_map _ _
  | @decision i h n child next e a sub hchoice _ ih =>
    rw [play, PMF.pure_bind]
    let k := σ i h
    let μ : PMF (Leaf (child k)) := play (fun j h' => PMF.pure (σ j h')) (child k)
    let pay (l : Σ c, Leaf (child c)) := leafPayoff (child l.1) l.2
    change (μ.map (Sigma.mk (β := fun c => Leaf (child c)) k)).map pay = PMF.pure (sub a).outcome
    rw [PMF.map_comp]
    change μ.map (leafPayoff (child k)) = PMF.pure (sub a).outcome
    exact (ih k).trans (congrArg PMF.pure (congrArg (fun j => (sub j).outcome) hchoice))

/-- **Finite extensive-form games with information sets.** A finite tree has terminal payoff
vectors, chance nodes with probabilities on their nonempty sets of children, and decision nodes
at which player $i$ chooses from the menu associated with the node's information set. Every
information set occurs somewhere in the tree, even if play reaches it with probability zero.

A pure plan chooses at every information set. A mixed strategy samples a complete plan once,
independently across players. A behavior strategy draws from the local choice distribution at
each visit. Each profile determines a distribution on terminal histories. The pure strategic
form gives each player the expected terminal payoff. In a compatible chance-free tree, the
payoff distribution of pure play is concentrated on its perfect-information outcome.
No perfect recall or equivalence of mixed and behavior strategies is required.

Source: B. von Stengel, [“Equilibrium Computation for Two-Player Games in Strategic and
Extensive Form”](http://www.maths.lse.ac.uk/Personal/stengel/TEXTE/agt-stengel.pdf), in
*Algorithmic Game Theory* (2007), §§3.7 and 3.10, for strategic forms and randomization in
extensive games.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), authors’ revision 1.1 (2010), §5.2,
Definitions 5.2.1–5.2.2 and the discussion of randomization following them, for information
sets, complete plans and behavior strategies. -/
@[no_expose] noncomputable def finiteExtensiveFormGame (ι : Type u) (H : ι → Type v)
    (C : ∀ i, H i → Type w) [Fintype ι] [∀ i, Fintype (H i)]
    [∀ i h, Fintype (C i h)] [∀ i h, Nonempty (C i h)] :
    Realization ι H C where
  treeSemantics := {
    behaviorDistribution := fun t σ => play σ t
    behavior_leaf := fun _ _ => rfl
    behavior_chance := fun _ _ _ => rfl
    behavior_decision := fun _ _ _ _ => rfl }
  behaviorDistribution g σ := play σ g.tree
  behavior_eq _ _ := rfl
  pureDistribution g σ := play (fun i h => PMF.pure (σ i h)) g.tree
  pure_eq _ _ := rfl
  mixedDistribution g σ := (mixedProfileDistribution σ).bind
    fun s => play (fun i h => PMF.pure (s i h)) g.tree
  mixed_eq _ _ := rfl
  toStrategicGame g := {
    payoff := fun i s => expectedPayoff g.tree (play (fun j h => PMF.pure (s j h)) g.tree) i
    strategy_nonempty := fun _ => inferInstance }
  strategic_payoff _ _ _ := rfl
  perfectInfo_agreement _ _ _ _ := compatible_payoff

end MathlibExt.GameTheory.ExtensiveFormGameWanted
