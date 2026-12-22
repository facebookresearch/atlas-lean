/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Equilibrium refinements and purification

Statements of Selten's perfect equilibrium theorem, the Kreps–Wilson sequential equilibrium
theorem, the Kohlberg–Mertens structure theorem and Harsanyi's purification theorem.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.EquilibriumRefinementsPurificationWanted

open MeasureTheory

-- A finite extensive game: prefix-closed histories (reversed action lists), owners (none at
-- chance nodes), information labels, chance probabilities and terminal payoffs.
private structure FiniteExtensiveGame (ι I A : Type*) [Fintype A] [DecidableEq A] where
  -- the finite prefix-closed set of histories
  hist : Finset (List A)
  nil_mem : [] ∈ hist
  tail_mem : ∀ a h, a :: h ∈ hist → h ∈ hist
  -- the player moving at a decision node, none at chance nodes
  owner : List A → Option ι
  -- the information set of a decision node
  info : List A → I
  -- chance move probabilities
  chanceProb : List A → A → ℝ
  -- terminal payoffs
  payoff : ι → List A → ℝ
  info_consistent : ∀ h ∈ hist, ∀ h' ∈ hist, (∃ a, a :: h ∈ hist) → (∃ a, a :: h' ∈ hist) →
    (owner h).isSome → (owner h').isSome → info h = info h' →
    owner h = owner h' ∧ ∀ a, a :: h ∈ hist ↔ a :: h' ∈ hist
  chance_pos : ∀ h ∈ hist, owner h = none → ∀ a, a :: h ∈ hist → 0 < chanceProb h a
  chance_zero : ∀ h ∈ hist, owner h = none → ∀ a, a :: h ∉ hist → chanceProb h a = 0
  chance_sum : ∀ h ∈ hist, owner h = none → (∃ a, a :: h ∈ hist) → ∑ a, chanceProb h a = 1

variable {ι I A : Type*} [Fintype A] [DecidableEq A]

-- `h` is a decision node of player `i`.
private def IsDecision (G : FiniteExtensiveGame ι I A) (h : List A) (i : ι) : Prop :=
  h ∈ G.hist ∧ (∃ a, a :: h ∈ G.hist) ∧ G.owner h = some i

-- The available actions at `h`.
private def availActions (G : FiniteExtensiveGame ι I A) (h : List A) : Finset A :=
  Finset.univ.filter fun a => a :: h ∈ G.hist

open Classical in
-- The terminal histories.
private noncomputable def terminals (G : FiniteExtensiveGame ι I A) : Finset (List A) :=
  G.hist.filter fun z => ∀ a, a :: z ∉ G.hist

-- The probability of move `a` at `h` under the behavior profile `b`.
private def moveProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (h : List A) (a : A) :
    ℝ :=
  match G.owner h with
  | none => G.chanceProb h a
  | some _ => b (G.info h) a

-- The probability of reaching `z` from `x` under `b` (zero unless `x` is on the path to `z`).
private def condProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (x : List A) :
    List A → ℝ
  | [] => if x = [] then 1 else 0
  | a :: z => if a :: z = x then 1 else condProb G b x z * moveProb G b z a

-- The expected payoff of player `i` from `x` on under `b`.
private noncomputable def contPayoff (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (x : List A) (i : ι) : ℝ :=
  ∑ z ∈ terminals G, condProb G b x z * G.payoff i z

-- A behavior strategy profile.
private def IsBehaviorProfile (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → (∀ a, 0 ≤ b (G.info h) a) ∧
    (∀ a ∉ availActions G h, b (G.info h) a = 0) ∧ ∑ a, b (G.info h) a = 1

open Classical in
-- The profile that follows `b'` at the information sets of player `i` and `b` elsewhere.
private noncomputable def deviate (G : FiniteExtensiveGame ι I A) (i : ι) (b b' : I → A → ℝ) :
    I → A → ℝ :=
  fun J => if ∃ h, IsDecision G h i ∧ G.info h = J then b' J else b J

-- Nash equilibrium in behavior strategies.
private def IsNash (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∀ i b', IsBehaviorProfile G b' →
    contPayoff G (deviate G i b b') [] i ≤ contPayoff G b [] i

-- `x` roots a subgame.
private def IsSubgameRoot (G : FiniteExtensiveGame ι I A) (x : List A) : Prop :=
  x ∈ G.hist ∧ (∀ h i j, IsDecision G h i → IsDecision G x j → G.info h = G.info x → h = x) ∧
    ∀ h h' i j, IsDecision G h i → IsDecision G h' j → G.info h = G.info h' →
      (x.IsSuffix h ↔ x.IsSuffix h')

-- Subgame perfect equilibrium.
private def IsSubgamePerfect (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∀ x, IsSubgameRoot G x → ∀ i b', IsBehaviorProfile G b' →
    contPayoff G (deviate G i b b') x i ≤ contPayoff G b x i

-- The experience of player `i` along `h`: its own information labels and moves.
private def experience [DecidableEq ι] (G : FiniteExtensiveGame ι I A) (i : ι) :
    List A → List (I × A)
  | [] => []
  | a :: h => (if G.owner h = some i then [(G.info h, a)] else []) ++ experience G i h

-- Perfect recall.
private def HasPerfectRecall [DecidableEq ι] (G : FiniteExtensiveGame ι I A) : Prop :=
  ∀ h h' i, IsDecision G h i → IsDecision G h' i → G.info h = G.info h' →
    experience G i h = experience G i h'

-- A perturbation: positive minimum probabilities summing to less than one.
private def IsPerturbation (G : FiniteExtensiveGame ι I A) (η : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → (∀ a ∈ availActions G h, 0 < η (G.info h) a) ∧
    ∑ a ∈ availActions G h, η (G.info h) a < 1

-- Equilibrium of the perturbed game, with local optimality at every information set.
private def IsPerturbedEquilibrium [DecidableEq I] (G : FiniteExtensiveGame ι I A)
    (η b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧
    (∀ h i, IsDecision G h i → ∀ a ∈ availActions G h, η (G.info h) a ≤ b (G.info h) a) ∧
    ∀ h i, IsDecision G h i → ∀ c : A → ℝ, (∀ a ∈ availActions G h, η (G.info h) a ≤ c a) →
      (∀ a ∉ availActions G h, c a = 0) → ∑ a, c a = 1 →
        contPayoff G (Function.update b (G.info h) c) [] i ≤ contPayoff G b [] i

-- Completely mixed behavior profile.
private def IsCompletelyMixed (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → ∀ a ∈ availActions G h, 0 < b (G.info h) a

-- Perfect equilibrium: a limit of perturbed equilibria as the perturbations vanish.
private def IsPerfectEquilibrium [DecidableEq I] (G : FiniteExtensiveGame ι I A)
    (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∃ η bk : ℕ → I → A → ℝ, (∀ k, IsPerturbation G (η k)) ∧
    (∀ J a, Filter.Tendsto (fun k => η k J a) Filter.atTop (nhds 0)) ∧
    (∀ k, IsPerturbedEquilibrium G (η k) (bk k)) ∧
    ∀ J a, Filter.Tendsto (fun k => bk k J a) Filter.atTop (nhds (b J a))

/-- **Selten's theorem.** Selten (1975, Section 11, Theorem 6, p. 48, with Theorems 4 and 5 on the
agent normal form, and Section 8, Theorem 2 and its Corollary, p. 39; not read; unverified) states
that every perturbed game of a finite extensive game with perfect recall has an equilibrium, that
such a game has a perfect equilibrium, and that every perfect equilibrium is subgame perfect and a
Nash equilibrium.

The statement to prove here: let $\Gamma$ be a finite extensive game with a finite set $N$ of
players and a finite set $A$ of actions, given as follows. The histories form a finite set $H$ of
finite sequences of actions that contains the empty history $\varnothing$ and every initial segment
of its members; $ha$ denotes $h$ followed by the action $a$. Every history $h$ has an owner, which
is a player or chance, and an information label $\ell(h)$; every chance history $h$ has move
probabilities $\rho(h, a)$, positive for the available actions
$A(h) = \lbrace a : ha \in H \rbrace$, zero for the other actions, and summing to $1$ when $h$ has a
successor; and every player $i$ has a payoff $\pi_i(z)$ at every terminal history $z$, one with no
successor in $H$. A decision node of player $i$ is a history in $H$ with a successor that is owned
by $i$; two decision nodes with the same label have the same owner and the same available actions.

- A behavior profile assigns to every label $J$ a vector $b(J, \cdot)$ on $A$ such that, at every
  decision node $h$, $b(\ell(h), \cdot)$ is a probability vector supported on $A(h)$. The move
  probability of $a$ at $h$ is $\rho(h, a)$ at chance histories and $b(\ell(h), a)$ otherwise.
- $P_b(z \mid x)$ is the probability of reaching $z$ from $x$ under $b$: the product of the move
  probabilities along the path from $x$ to $z$ when $x$ is an initial segment of $z$, and $0$
  otherwise. The payoff of player $i$ from $x$ on is $V_i(b \mid x) = \sum_z P_b(z \mid x)
  \pi_i(z)$, summed over the terminal histories $z$.
- $(b'_i, b_{-i})$ is the profile that uses $b'$ at the labels of the decision nodes of $i$ and
  $b$ at all other labels. A behavior profile $b$ is a Nash equilibrium if
  $V_i((b'_i, b_{-i}) \mid \varnothing) \le V_i(b \mid \varnothing)$ for every player $i$ and
  every behavior profile $b'$.
- A history $x \in H$ roots a subgame if, when $x$ is a decision node, no other decision node has
  the label of $x$, and if for any two decision nodes with the same label either both or neither
  have $x$ as an initial segment. A behavior profile $b$ is subgame perfect if
  $V_i((b'_i, b_{-i}) \mid x) \le V_i(b \mid x)$ for every root $x$ of a subgame, every player
  $i$ and every behavior profile $b'$.
- The experience of player $i$ along a history is the sequence of pairs (label of the node,
  action taken) over the moves of $i$ on that history. The game has perfect recall if any two
  decision nodes of the same player with the same label give that player the same experience.
- A perturbation $\eta$ assigns to every decision node $h$ minimum probabilities
  $\eta(\ell(h), a) > 0$ for $a \in A(h)$ with $\sum_{a \in A(h)} \eta(\ell(h), a) < 1$. An
  equilibrium of the perturbed game $(\Gamma, \eta)$ is a behavior profile $b$ with
  $b(\ell(h), a) \ge \eta(\ell(h), a)$ for every decision node $h$ and $a \in A(h)$ such that,
  for every decision node $h$ of a player $i$, replacing $b(\ell(h), \cdot)$ alone by any
  probability vector $c$ supported on $A(h)$ with $c(a) \ge \eta(\ell(h), a)$ on $A(h)$ does not
  raise $V_i(\cdot \mid \varnothing)$.
- $b$ is completely mixed if $b(\ell(h), a) > 0$ for every decision node $h$ and every
  $a \in A(h)$. A behavior profile $b$ is a perfect equilibrium if there are perturbations
  $\eta^k$ converging to $0$ and equilibria $b^k$ of the perturbed games $(\Gamma, \eta^k)$
  converging to $b$, both pointwise.

If $\Gamma$ has perfect recall, then:

1. every perturbed game $(\Gamma, \eta)$ has an equilibrium, and all its equilibria are
   completely mixed;
2. $\Gamma$ has a perfect equilibrium;
3. every perfect equilibrium is subgame perfect and a Nash equilibrium.

Sources: Reinhard Selten, *Reexamination of the perfectness concept for equilibrium points in
extensive games*, *International Journal of Game Theory* 4(1):25–55, 1975,
https://doi.org/10.1007/bf01766400, Theorem 6, Section 11, p. 48 (clause 2, via Theorems 4
and 5 on the agent normal form, which also give the existence part of clause 1), and Theorem 2
and its Corollary, Section 8, p. 39 (clause 3) (not read; unverified). That every perturbed
equilibrium is completely mixed is immediate from the definition and is this formalization's
own addition. -/
public theorem_wanted selten_trembling_hand_perfect_equilibrium_existence
    [Fintype ι] [DecidableEq ι] [DecidableEq I] (G : FiniteExtensiveGame ι I A) :
    HasPerfectRecall G →
    (∀ η, IsPerturbation G η → (∃ b, IsPerturbedEquilibrium G η b) ∧
      ∀ b, IsPerturbedEquilibrium G η b → IsCompletelyMixed G b) ∧
    (∃ b, IsPerfectEquilibrium G b) ∧
    ∀ b, IsPerfectEquilibrium G b → IsSubgamePerfect G b ∧ IsNash G b

open Classical in
-- The probability of reaching the information set of `h`.
private noncomputable def infoProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (h : List A) : ℝ :=
  ∑ x ∈ G.hist, if (∃ j, IsDecision G x j) ∧ G.info x = G.info h then condProb G b [] x else 0

-- Consistency of an assessment `(b, μ)`.
private def IsConsistent (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (μ : List A → ℝ) :
    Prop :=
  ∃ bk : ℕ → I → A → ℝ, (∀ k, IsBehaviorProfile G (bk k) ∧ IsCompletelyMixed G (bk k)) ∧
    (∀ J a, Filter.Tendsto (fun k => bk k J a) Filter.atTop (nhds (b J a))) ∧
    ∀ h i, IsDecision G h i → Filter.Tendsto
      (fun k => condProb G (bk k) [] h / infoProb G (bk k) h) Filter.atTop (nhds (μ h))

open Classical in
-- The expected payoff at the information set of `h` under the beliefs `μ`.
private noncomputable def beliefPayoff (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (μ : List A → ℝ) (h : List A) (i : ι) : ℝ :=
  ∑ x ∈ G.hist, if (∃ j, IsDecision G x j) ∧ G.info x = G.info h then
    μ x * contPayoff G b x i else 0

-- Sequential equilibrium.
private def IsSequentialEquilibrium (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (μ : List A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ IsConsistent G b μ ∧ ∀ h i, IsDecision G h i →
    ∀ b', IsBehaviorProfile G b' →
      beliefPayoff G (deviate G i b b') μ h i ≤ beliefPayoff G b μ h i

open Classical in
-- The game `G` with the terminal payoff vector `v`.
private noncomputable def withPayoff (G : FiniteExtensiveGame ι I A)
    (v : ι → terminals G → ℝ) : FiniteExtensiveGame ι I A :=
  { G with payoff := fun i z => if hz : z ∈ terminals G then v i ⟨z, hz⟩ else 0 }

open Classical in
-- The outcome distribution on terminal histories (zero elsewhere).
private noncomputable def outcomeDistribution (G : FiniteExtensiveGame ι I A)
    (b : I → A → ℝ) : List A → ℝ :=
  fun z => if z ∈ terminals G then condProb G b [] z else 0

/-- **Kreps–Wilson theorem.** Kreps and Wilson (1982, Section 6, Propositions 1 and 3, p. 876, and
Theorem 2, p. 881, and Section 7, Proposition 5, p. 882; not read; unverified) state that every
finite extensive game with perfect recall has a sequential equilibrium, that every perfect
equilibrium is the strategy part of a sequential equilibrium, that the strategies of every
sequential equilibrium are subgame perfect, and that for generic terminal payoffs the set of outcome
distributions of sequential equilibria is finite.

The statement to prove here: let $\Gamma$ be a finite extensive game with a finite set $N$ of
players and a finite set $A$ of actions: a finite set $H$ of histories (finite action sequences,
containing the empty history $\varnothing$ and closed under initial segments; $ha$ is $h$ followed
by $a$), owners (a player or chance), information labels $\ell(h)$, chance probabilities
$\rho(h, a)$ positive on the available actions $A(h) = \lbrace a : ha \in H \rbrace$, zero elsewhere
and summing to $1$ at chance histories with a successor, and payoffs $\pi_i(z)$ at the terminal
histories $z$ (those with no successor). A decision node of player $i$ is a history with a successor
owned by $i$; decision nodes with equal labels have equal owners and equal available actions.

- A behavior profile assigns to every label $J$ a vector $b(J, \cdot)$ on $A$ such that, at every
  decision node $h$, $b(\ell(h), \cdot)$ is a probability vector supported on $A(h)$; it is
  completely mixed if moreover $b(\ell(h), a) > 0$ for every $a \in A(h)$. The move probability
  of $a$ at $h$ is $\rho(h, a)$ at chance histories and $b(\ell(h), a)$ otherwise.
  $P_b(z \mid x)$ is the product of the move probabilities along the path from $x$ to $z$ when
  $x$ is an initial segment of $z$, and $0$ otherwise, and
  $V_i(b \mid x) = \sum_z P_b(z \mid x) \pi_i(z)$ over the terminal histories $z$.
  $(b'_i, b_{-i})$ uses $b'$ at the labels of the decision nodes of $i$ and $b$ elsewhere.
- The experience of player $i$ along a history is the sequence of pairs (label of the node,
  action taken) over the moves of $i$ on that history; the game has perfect recall if any two
  decision nodes of the same player with the same label give that player the same experience.
- A history $x \in H$ roots a subgame if, when $x$ is a decision node, no other decision node has
  the label of $x$, and if for any two decision nodes with the same label either both or neither
  have $x$ as an initial segment. A behavior profile $b$ is subgame perfect if
  $V_i((b'_i, b_{-i}) \mid x) \le V_i(b \mid x)$ for every root $x$ of a subgame, every player
  $i$ and every behavior profile $b'$.
- A perturbation $\eta$ assigns to every decision node $h$ minimum probabilities
  $\eta(\ell(h), a) > 0$ for $a \in A(h)$ with $\sum_{a \in A(h)} \eta(\ell(h), a) < 1$. An
  equilibrium of the perturbed game $(\Gamma, \eta)$ is a behavior profile $b$ with
  $b(\ell(h), a) \ge \eta(\ell(h), a)$ for every decision node $h$ and $a \in A(h)$ such that,
  for every decision node $h$ of a player $i$, replacing $b(\ell(h), \cdot)$ alone by any
  probability vector $c$ supported on $A(h)$ with $c(a) \ge \eta(\ell(h), a)$ on $A(h)$ does not
  raise $V_i(\cdot \mid \varnothing)$. A behavior profile $b$ is a perfect equilibrium if there
  are perturbations $\eta^k$ converging to $0$ and equilibria $b^k$ of the perturbed games
  $(\Gamma, \eta^k)$ converging to $b$, both pointwise.
- A belief system $\mu$ assigns a real number $\mu(x)$ to every history. The probability of the
  information set of a decision node $h$ is $P_b(\ell(h)) = \sum_x P_b(x \mid \varnothing)$
  over the decision nodes $x$ with $\ell(x) = \ell(h)$. The assessment $(b, \mu)$ is consistent
  if there are completely mixed behavior profiles $b^k$ converging to $b$ pointwise with
  $P_{b^k}(h \mid \varnothing) / P_{b^k}(\ell(h)) \to \mu(h)$ at every decision node $h$.
- The expected payoff of player $i$ at the information set of $h$ is
  $\Pi_i(b \mid h, \mu) = \sum_x \mu(x) V_i(b \mid x)$ over the decision nodes $x$ with
  $\ell(x) = \ell(h)$. The assessment $(b, \mu)$ is a sequential equilibrium if $b$ is a
  behavior profile, $(b, \mu)$ is consistent, and
  $\Pi_i((b'_i, b_{-i}) \mid h, \mu) \le \Pi_i(b \mid h, \mu)$ for every decision node $h$ of
  every player $i$ and every behavior profile $b'$.
- For a payoff vector $v \in \mathbb{R}^{N \times Z}$, where $Z$ is the set of terminal
  histories, $\Gamma_v$ is the game with the same tree, labels and chance probabilities and
  terminal payoffs $v$. The outcome distribution of $b$ is $z \mapsto P_b(z \mid \varnothing)$
  on $Z$.

If $\Gamma$ has perfect recall, then:

1. a sequential equilibrium exists;
2. for every perfect equilibrium $b$ there is a belief system $\mu$ such that $(b, \mu)$ is a
   sequential equilibrium;
3. if $(b, \mu)$ is a sequential equilibrium, then $b$ is subgame perfect;
4. there is a closed set $C \subseteq \mathbb{R}^{N \times Z}$ of Lebesgue measure zero such that
   for every $v \notin C$ the set of outcome distributions of sequential equilibria of
   $\Gamma_v$ is finite.

Sources: David M. Kreps and Robert Wilson, *Sequential Equilibria*, *Econometrica*
50(4):863–894, 1982, https://doi.org/10.2307/1912767, Section 6, Proposition 1, p. 876
(clause 1); Section 7, Proposition 5, p. 882 (clause 2); Section 6, Proposition 3, p. 876
(clause 3); Section 6, Theorem 2, p. 881, with its definition of a generic game on
p. 878 (clause 4) (not read; unverified). -/
public theorem_wanted kreps_wilson_sequential_equilibrium_existence
    [Fintype ι] [DecidableEq ι] [DecidableEq I] (G : FiniteExtensiveGame ι I A) :
    HasPerfectRecall G →
    (∃ b μ, IsSequentialEquilibrium G b μ) ∧
    (∀ b, IsPerfectEquilibrium G b → ∃ μ, IsSequentialEquilibrium G b μ) ∧
    (∀ b μ, IsSequentialEquilibrium G b μ → IsSubgamePerfect G b) ∧
    ∃ C : Set (ι → terminals G → ℝ), IsClosed C ∧ volume C = 0 ∧ ∀ v ∉ C,
      {d | ∃ b μ, IsSequentialEquilibrium (withPayoff G v) b μ ∧
        d = outcomeDistribution (withPayoff G v) b}.Finite

variable {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

-- The expectation of `H` when player `i` plays `x` and the others play `σ`.
private def expectAgainst (H : (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) (i : ι) (x : S i) : ℝ :=
  ∑ s, (∏ j, Function.update σ i (fun y => if y = x then 1 else 0) j (s j)) * H s

-- Mixed Nash equilibrium of a finite game, with mixed strategies as weight vectors.
private def IsNashMixed (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) : Prop :=
  (∀ j, σ j ∈ stdSimplex ℝ (S j)) ∧
    ∀ i x, expectAgainst (G i) σ i x ≤ ∑ s, (∏ j, σ j (s j)) * G i s

-- The equilibrium graph.
private def nashGraph (S : ι → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    Set ((ι → (∀ j, S j) → ℝ) × (∀ j, S j → ℝ)) :=
  {p | IsNashMixed p.1 p.2}

-- The average payoff of a pure strategy over the opponents' pure profiles.
private noncomputable def avgPayoff (G : ι → (∀ j, S j) → ℝ) (i : ι) (x : S i) : ℝ :=
  (∑ s : ∀ j, S j, if s i = x then G i s else 0) /
    ((∏ j ∈ Finset.univ.erase i, Fintype.card (S j) : ℕ) : ℝ)

-- The Kohlberg–Mertens map, as a game.
private noncomputable def kmTheta (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) :
    ι → (∀ j, S j) → ℝ :=
  fun i s => G i s - avgPayoff G i (s i) + (σ i (s i) + expectAgainst (G i) σ i (s i))

-- The perturbed game in which every player trembles towards `τ` with probability `δ`.
private def perturbedGame (G : ι → (∀ j, S j) → ℝ) (δ : ι → ℝ) (τ : ∀ j, S j → ℝ) :
    ι → (∀ j, S j) → ℝ :=
  fun i s => ∑ t, (∏ j, ((1 - δ j) * (if t j = s j then 1 else 0) + δ j * τ j (t j))) * G i t

-- The stability property of a set of profiles.
private def IsStabilizing (G : ι → (∀ j, S j) → ℝ) (T : Set (∀ j, S j → ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ₀ > 0, ∀ τ : ∀ j, S j → ℝ, (∀ j, τ j ∈ stdSimplex ℝ (S j)) →
    (∀ j y, 0 < τ j y) → ∀ δ : ι → ℝ, (∀ j, 0 < δ j ∧ δ j < δ₀) →
      ∃ σ, IsNashMixed (perturbedGame G δ τ) σ ∧ ∃ t ∈ T, dist σ t < ε

-- A stable set of equilibria.
private def IsStableSet (G : ι → (∀ j, S j) → ℝ) (T : Set (∀ j, S j → ℝ)) : Prop :=
  IsClosed T ∧ (∀ σ ∈ T, IsNashMixed G σ) ∧ IsStabilizing G T ∧
    ∀ T' ⊆ T, IsClosed T' → IsStabilizing G T' → T' = T

/-- **Kohlberg–Mertens theorem.** Kohlberg and Mertens (1986, Section 3.2, Theorem 1 and its proof,
pp. 1021–1022, and Section 3.5, p. 1027; not read; unverified) state that the graph of the Nash
equilibrium correspondence over the space of games is homeomorphic to the space of games, by a
homeomorphism that is joined to the projection by a proper linear homotopy, so that their extensions
to the one-point compactifications are homotopic, and that every game has a stable set of equilibria
contained in a single connected component of its set of equilibria.

The statement to prove here: fix a finite set $N$ of players and nonempty finite pure strategy sets
$S_i$, let $S = \prod_j S_j$, and let $\mathcal{G} = \mathbb{R}^{N \times S}$ be the space of games,
a game $G$ giving player $i$ the payoff $G_i(s)$ at $s \in S$. A mixed profile is a family
$\sigma = (\sigma_j)_j$ of vectors $\sigma_j \in \mathbb{R}^{S_j}$; for a pure strategy $x \in S_i$
and a function $H$ on $S$, $H(x, \sigma_{-i}) = \sum_{s \in S} \prod_{j \ne i} \sigma_j(s_j) \,
H(s)$ over the profiles $s$ with $s_i = x$, and $H(\sigma) = \sum_{s \in S} \prod_j \sigma_j(s_j) \,
H(s)$. The profile $\sigma$ is a mixed Nash equilibrium of $G$ if every $\sigma_j$ lies in the
probability simplex $\Delta(S_j)$ and $G_i(x, \sigma_{-i}) \le G_i(\sigma)$ for every $i$ and
$x \in S_i$. The equilibrium graph $E \subseteq \mathcal{G} \times \prod_j \mathbb{R}^{S_j}$ is the
set of pairs $(G, \sigma)$ with $\sigma$ a mixed Nash equilibrium of $G$, with the subspace
topology, and $p(G, \sigma) = G$.

For a game $G$ let $g_i(x) = |S_{-i}|^{-1} \sum_{s : s_i = x} G_i(s)$ be its averages, where
$|S_{-i}| = \prod_{j \ne i} |S_j|$, and $\tilde G_i(s) = G_i(s) - g_i(s_i)$. Let
$\theta(G, \sigma)$ be the game with payoffs
$\theta(G, \sigma)_i(s) = \tilde G_i(s) + \sigma_i(s_i) + G_i(s_i, \sigma_{-i})$.

1. There is a homeomorphism $e \colon E \to \mathcal{G}$ that equals $\theta$. For every game
   $G'$, writing $e^{-1}(G') = (G, \sigma)$ and $g'$ and $\tilde G'$ for the averages and the
   remainder of $G'$: $G_i(s) = G'_i(s) - \sigma_i(s_i) - \tilde G'_i(s_i, \sigma_{-i})$ for all
   $i$ and $s$, and every $\sigma_i$ is the point of $\Delta(S_i)$ nearest to $g'_i$ in the
   Euclidean distance, that is $\sum_y (g'_i(y) - \sigma_i(y))^2 \le
   \sum_y (g'_i(y) - \tau(y))^2$ for every $\tau \in \Delta(S_i)$.
2. The linear homotopy $[0, 1] \times E \to \mathcal{G}$,
   $(t, (G, \sigma)) \mapsto (1 - t) G + t \, \theta(G, \sigma)$, is a proper map.
3. On the one-point compactifications $E \cup \lbrace \infty \rbrace$ and
   $\mathcal{G} \cup \lbrace \infty \rbrace$ there are continuous maps $\bar p$ and
   $\bar \theta$ that extend $p$ and $\theta$ and fix $\infty$, and a homeomorphism $h$ equal to
   $\bar \theta$, such that $\bar p$ is homotopic to $\bar \theta$ and $h^{-1} \circ \bar p$ is
   homotopic to the identity.
4. For a game $G$, completely mixed vectors $\tau_j \in \Delta(S_j)$ (all entries positive) and
   numbers $\delta_j$, let $G(\delta, \tau)$ be the game whose payoff at $s$ is the expected
   payoff of $G$ when every player $j$ plays $s_j$ with probability $1 - \delta_j$ and the
   mixed strategy $\tau_j$ with probability $\delta_j$. A set $T$ of mixed profiles is stable for
   $G$ if it is closed, consists of mixed Nash equilibria of $G$, has the property that for every
   $\varepsilon > 0$ there is $\delta_0 > 0$ such that for every completely mixed $\tau$ and
   every $\delta$ with $0 < \delta_j < \delta_0$ for all $j$ some mixed Nash equilibrium of
   $G(\delta, \tau)$ lies at distance less than $\varepsilon$, in the maximum norm, from some
   point of $T$, and no closed proper subset of $T$ has this property. Then every game $G$ has a
   stable set contained in a single connected component of its set of mixed Nash equilibria.

Sources: Elon Kohlberg and Jean-François Mertens, *On the Strategic Stability of Equilibria*,
*Econometrica* 54(5):1003–1037, 1986, https://doi.org/10.2307/1912320, Section 3.2, Theorem 1
and its proof, pp. 1021–1022 (clauses 1 to 3), and Section 3.5, p. 1027 (clause 4)
(not read; unverified). The description of the inverse by nearest points in clause 1 and the
compactification form of the homotopy in clause 3 are this formalization's own formulation. -/
public theorem_wanted kohlberg_mertens_structure_theorem [∀ i, Nonempty (S i)] :
    (∃ e : nashGraph S ≃ₜ (ι → (∀ j, S j) → ℝ),
      (∀ x : nashGraph S, e x = kmTheta x.1.1 x.1.2) ∧
      (∀ G' i s, (e.symm G').1.1 i s = G' i s - (e.symm G').1.2 i (s i) -
        expectAgainst (fun t => G' i t - avgPayoff G' i (t i)) (e.symm G').1.2 i (s i)) ∧
      ∀ G' i, (e.symm G').1.2 i ∈ stdSimplex ℝ (S i) ∧
        ∀ τ ∈ stdSimplex ℝ (S i), ∑ y, (avgPayoff G' i y - (e.symm G').1.2 i y) ^ 2 ≤
          ∑ y, (avgPayoff G' i y - τ y) ^ 2) ∧
    IsProperMap (fun q : unitInterval × nashGraph S =>
      (1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • kmTheta q.2.1.1 q.2.1.2) ∧
    (∃ (P Θ : C(OnePoint (nashGraph S), OnePoint (ι → (∀ j, S j) → ℝ)))
      (h : OnePoint (nashGraph S) ≃ₜ OnePoint (ι → (∀ j, S j) → ℝ)),
      (∀ x : nashGraph S, P x = ((x.1.1 : ι → (∀ j, S j) → ℝ) : OnePoint _)) ∧
      P OnePoint.infty = OnePoint.infty ∧
      (∀ x : nashGraph S, Θ x = ((kmTheta x.1.1 x.1.2 : ι → (∀ j, S j) → ℝ) : OnePoint _)) ∧
      Θ OnePoint.infty = OnePoint.infty ∧ (∀ y, h y = Θ y) ∧ P.Homotopic Θ ∧
      ((⟨h.symm, h.symm.continuous⟩ : C(_, _)).comp P).Homotopic (ContinuousMap.id _)) ∧
    ∀ G : ι → (∀ j, S j) → ℝ, ∃ T, IsStableSet G T ∧
      ∃ σ ∈ T, T ⊆ connectedComponentIn {τ | IsNashMixed G τ} σ

-- Regular equilibrium: the defining map of the equilibrium has a bijective derivative.
private def IsRegularNash (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) : Prop :=
  IsNashMixed G σ ∧ ∃ sb : ∀ j, S j, (∀ j, 0 < σ j (sb j)) ∧ Function.Bijective
    (fderiv ℝ (fun τ : ∀ j, S j → ℝ => fun i x => if x = sb i then ∑ y, τ i y - 1 else
      τ i x * (expectAgainst (G i) τ i x - expectAgainst (G i) τ i (sb i))) σ)

-- The interim payoff of action `x` at the type `θ` in the disturbed game.
private noncomputable def interimPayoff (G : ι → (∀ j, S j) → ℝ) (ε : ℝ)
    (ν : ι → Measure ((∀ j, S j) → ℝ)) (β : ∀ j, ((∀ j, S j) → ℝ) → S j → ℝ) (i : ι)
    (θ : (∀ j, S j) → ℝ) (x : S i) : ℝ :=
  let σb : ∀ j, S j → ℝ := fun j y => integral (ν j) (fun θ' => β j θ' y)
  expectAgainst (G i) σb i x + ε * expectAgainst θ σb i x

-- Bayesian equilibrium of the disturbed game.
private def IsDisturbedBayesEq (G : ι → (∀ j, S j) → ℝ) (ε : ℝ)
    (ν : ι → Measure ((∀ j, S j) → ℝ)) (β : ∀ j, ((∀ j, S j) → ℝ) → S j → ℝ) : Prop :=
  (∀ i θ, β i θ ∈ stdSimplex ℝ (S i)) ∧ (∀ i x, Measurable fun θ => β i θ x) ∧
    ∀ i, Filter.Eventually (fun θ => ∀ x, 0 < β i θ x → ∀ y,
      interimPayoff G ε ν β i θ y ≤ interimPayoff G ε ν β i θ x) (ae (ν i))

/-- **Harsanyi's purification theorem.** Harsanyi (1973, Theorem 1 and its Corollary, p. 9,
Theorem 2, p. 10, and Theorem 7, p. 20; not read; unverified) states that in every equilibrium of a
game with randomly disturbed payoffs almost every type of every player uses a pure strategy, and
that for almost all games every equilibrium is the limit, as the disturbances vanish, of the
strategy distributions induced by pure-strategy equilibria of the disturbed games.

The statement to prove here: fix a finite set $N$ of players, nonempty finite pure strategy sets
$S_i$ with $S = \prod_j S_j$, and a game with payoffs $G_i(s)$. Mixed strategies are vectors
$\sigma_j \in \mathbb{R}^{S_j}$; for a function $H$ on $S$ and $x \in S_i$ write $H(x, \sigma_{-i})
= \sum_{s : s_i = x} \prod_{j \ne i} \sigma_j(s_j) \, H(s)$ and $H(\sigma) = \sum_s \prod_j
\sigma_j(s_j) \, H(s)$, and let $\Delta(S_j)$ be the probability simplex in $\mathbb{R}^{S_j}$.

For every player $i$ let $\nu_i$ be a probability measure on the type space $\mathbb{R}^S$ with
a density $f_i$ with respect to Lebesgue measure, where $f_i$ is continuously differentiable,
nonnegative and vanishes outside a bounded set. For $\varepsilon > 0$, in the disturbed game
$G^{\varepsilon}$ every player $i$ independently draws a type $\theta \in \mathbb{R}^S$ from
$\nu_i$ and receives $G_i(s) + \varepsilon \theta(s)$. A strategy of player $i$ is a map
$\beta_i$ from types to $\Delta(S_i)$ with $\theta \mapsto \beta_i(\theta)(x)$ measurable for
every $x$; its average is $\bar \sigma_i(x) = \int \beta_i(\theta)(x) \, d\nu_i(\theta)$. The
interim payoff of $x \in S_i$ at the type $\theta$ is
$W_i(\theta, x) = G_i(x, \bar \sigma_{-i}) + \varepsilon \theta(x, \bar \sigma_{-i})$, and the
strategies form a Bayesian equilibrium if for every $i$ and $\nu_i$-almost every $\theta$ every
$x$ with $\beta_i(\theta)(x) > 0$ maximizes $W_i(\theta, \cdot)$ over $S_i$.

A mixed Nash equilibrium $\sigma$ of $G$ (every $\sigma_j \in \Delta(S_j)$ and
$G_i(x, \sigma_{-i}) \le G_i(\sigma)$ for all $i$ and $x$) is regular if for some pure profile
$\bar s$ with $\sigma_j(\bar s_j) > 0$ for every $j$ the map
$\tau \mapsto (F_i(\tau)(x))_{i, x}$ on $\prod_j \mathbb{R}^{S_j}$, with
$F_i(\tau)(\bar s_i) = \sum_y \tau_i(y) - 1$ and
$F_i(\tau)(x) = \tau_i(x) \big(G_i(x, \tau_{-i}) - G_i(\bar s_i, \tau_{-i})\big)$ for
$x \ne \bar s_i$, has a bijective derivative at $\sigma$.

1. (Essential purity.) For every $\varepsilon > 0$ and every Bayesian equilibrium of
   $G^{\varepsilon}$, for every player $i$ and $\nu_i$-almost every type $\theta$ there is
   $x \in S_i$ with $W_i(\theta, y) < W_i(\theta, x)$ for every $y \ne x$ and
   $\beta_i(\theta)(x) = 1$.
2. (Purification.) For every regular equilibrium $\sigma$ there are $\bar \varepsilon > 0$ and,
   for every $\varepsilon$, pure strategy maps $b^{\varepsilon}_i$ from types to $S_i$ such that
   for every $\varepsilon \in (0, \bar \varepsilon)$ every set
   $\lbrace \theta : b^{\varepsilon}_i(\theta) = x \rbrace$ is measurable and the point-mass
   strategies $\theta \mapsto b^{\varepsilon}_i(\theta)$ form a Bayesian equilibrium of
   $G^{\varepsilon}$, and $\nu_i(\lbrace \theta : b^{\varepsilon}_i(\theta) = x \rbrace) \to
   \sigma_i(x)$ as $\varepsilon \to 0^{+}$ for every $i$ and $x \in S_i$.

Sources: John C. Harsanyi, *Games with randomly disturbed payoffs: A new rationale for
mixed-strategy equilibrium points*, *International Journal of Game Theory* 2(1):1–23, 1973,
https://doi.org/10.1007/bf01737554, Theorem 1 and its Corollary, p. 9, and Theorem 2, p. 10
(clause 1), and Theorem 7, p. 20, with its definition of almost all games
on p. 19 (clause 2) (not read; unverified). Stating clause 2 for regular equilibria, rather than for
quasi-strong equilibria of almost all games, is this formalization's own formulation. -/
public theorem_wanted harsanyi_purification_theorem [∀ i, Nonempty (S i)]
    (G : ι → (∀ j, S j) → ℝ) (ν : ι → Measure ((∀ j, S j) → ℝ)) :
    (∀ i, IsProbabilityMeasure (ν i)) →
    (∀ i, ∃ f : ((∀ j, S j) → ℝ) → ℝ, ContDiff ℝ 1 f ∧ (∀ θ, 0 ≤ f θ) ∧
      Bornology.IsBounded {θ | f θ ≠ 0} ∧
      ν i = volume.withDensity fun θ => ENNReal.ofReal (f θ)) →
    (∀ ε > 0, ∀ β, IsDisturbedBayesEq G ε ν β → ∀ i, Filter.Eventually (fun θ => ∃ x,
      (∀ y, y ≠ x → interimPayoff G ε ν β i θ y < interimPayoff G ε ν β i θ x) ∧
        β i θ x = 1) (ae (ν i))) ∧
    ∀ σ, IsRegularNash G σ → ∃ εb > 0, ∃ b : ℝ → ∀ j, ((∀ j, S j) → ℝ) → S j,
      (∀ ε ∈ Set.Ioo 0 εb, (∀ i x, MeasurableSet {θ | b ε i θ = x}) ∧
        IsDisturbedBayesEq G ε ν fun j θ y => if b ε j θ = y then 1 else 0) ∧
      ∀ i x, Filter.Tendsto (fun ε => (ν i {θ | b ε i θ = x}).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ i x))

end WantedExt.GameTheory.EquilibriumRefinementsPurificationWanted
