/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Order.SupClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Aggregative games and backward reply correspondences

Acemoglu and Jensen's aggregative games (`AggregativeGame`): each player's payoff depends on the
others' strategies only through an additively separable aggregate `g(s) = H(∑ i, h i (s i))`, as
`π_i(s, t) = Π_i(s_i, g(s), t)` for reduced payoffs `Π_i` and a parameter `t`. A strategy profile
is an equilibrium (`AggregativeGame.IsEquilibrium`) when every player's strategy maximizes her
reduced payoff given the others' strategies, and its aggregate is then an equilibrium aggregate
(`AggregativeGame.IsEquilibriumAggregate`). A player's best replies depend on the others only
through the sum of their `h j (s j)` (`AggregativeGame.bestReply_eq_reducedBestReply`), which
gives the reduced best replies (`AggregativeGame.reducedBestReply`). For an aggregate `Q`, the
backward reply correspondence (`AggregativeGame.backwardReply`) collects the best replies
consistent with `Q`, and the aggregate backward reply correspondence
(`AggregativeGame.aggregateBackwardReply`) the aggregates of the profiles of such replies; a
value `Q` is an equilibrium aggregate exactly when it is one of its own aggregate backward
replies (`AggregativeGame.isEquilibriumAggregate_iff_mem_aggregateBackwardReply`). A game has
strategic substitutes (`HasStrategicSubstitutes`) when its strategy sets are lattices and each
payoff is supermodular in the player's own strategy and has decreasing differences in her
strategy and the others'.

## Main definitions

* `AggregativeGame`: an aggregative game, with the source's standing assumptions.
* `AggregativeGame.HasStrictlyIncreasingInner`: every inner function `h_i` is strictly increasing.
  The source requires this of its scalar inner functions; the base structure relaxes it.
* `AggregativeGame.IsEquilibrium` and `AggregativeGame.IsEquilibriumAggregate`: equilibria and
  equilibrium aggregates.
* `AggregativeGame.reducedBestReply`: best replies as a function of the others' aggregate.
* `AggregativeGame.backwardReply` and `AggregativeGame.aggregateBackwardReply`: the backward reply
  correspondences.
* `HasStrategicSubstitutes`: games with strategic substitutes.

## Implementation notes

Strategies are points of `Fin N → ℝ` and parameters points of `Fin M → ℝ`, both ordered
componentwise; a strategy profile is a function on the players, and player `i`'s deviation to `x`
from the profile `s` is `Function.update s i x`. An aggregative game records its aggregator
through `H` and the `h i`, and its reduced payoffs at every real aggregate. The reduced best reply
to a real `y` is empty unless `y` is a value `∑_{j ≠ i} h_j(s_j)` of the others' aggregate, with
`s_j ∈ S_j`, so that a backward reply to `Q` is exactly a best reply to strategies of the others
that give, with it, the aggregate `Q` (`AggregativeGame.mem_backwardReply_iff`); the backward
replies thus depend on the reduced payoffs only at the aggregates of strategy profiles. Parameters
range over the subtype of the parameter set `T`. When the strategy sets are
nonempty, the equilibria at a parameter are the Nash equilibria of the strategic game the
aggregative game defines there (`AggregativeGame.isNash_toStrategicGame_iff`).

## References

* D. Acemoglu and M. K. Jensen, *Aggregate comparative statics*, Games and Economic Behavior 81
  (2013), 27–49, Sections 2–3.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Finset

/-- **Aggregative game.** An aggregative game has a finite set `I` of players, strategy sets
`S_i ⊆ ℝ^N` whose product `S` is compact, a set `T ⊆ ℝ^M` of parameters, an aggregator
`g(s) = H(∑_{i ∈ I} h_i(s_i))`, continuous on `S`, where `H : ℝ → ℝ` is strictly increasing and
the `h_i : ℝ^N → ℝ` are increasing, `x ≤ y` componentwise implying `h_i(x) ≤ h_i(y)`, and reduced
payoffs `Π_i : ℝ^N × ℝ × ℝ^M → ℝ`. Player `i`'s payoff `π_i(s, t) = Π_i(s_i, g(s), t)` is upper
semicontinuous on `S × T` and, for each `s_i ∈ S_i`, continuous in `(s_{-i}, t)` on `S_{-i} × T`.

Source: introduced here, for the aggregative games of D. Acemoglu and M. K. Jensen, "Aggregate
comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in the author's copy
posted by the MIT Department of Economics), Section 2, Definition 1 and the standing assumptions
before it (p. 29), which call a game aggregative when its payoffs can be written so, with strictly
increasing `h_i : ℝ → ℝ` and reduced payoffs on `S_i × X × T` for a set `X ⊆ ℝ` of aggregates,
and which summarize an aggregative game by its reduced payoffs, strategy sets, aggregator and
parameter, as here; its Section 5.4 (pp. 43–44) takes `h_i(q_i, a_i) = q_i` on strategies
`(q_i, a_i) ∈ ℝ^2`, which is increasing but not strictly. -/
structure AggregativeGame (ι : Type*) [Fintype ι] [DecidableEq ι] (N M : ℕ) where
  /-- Player `i`'s strategy set `S_i ⊆ ℝ^N`. -/
  S : ι → Set (Fin N → ℝ)
  /-- The set `T ⊆ ℝ^M` of parameters. -/
  T : Set (Fin M → ℝ)
  /-- The outer function `H` of the aggregator `g(s) = H(∑_i h_i(s_i))`. -/
  H : ℝ → ℝ
  /-- The inner functions `h_i` of the aggregator `g(s) = H(∑_i h_i(s_i))`. -/
  h : ι → (Fin N → ℝ) → ℝ
  /-- Player `i`'s reduced payoff `Π_i(x, Q, t)` at her strategy `x`, an aggregate `Q` and a
  parameter `t`. -/
  reducedPayoff : ι → (Fin N → ℝ) → ℝ → (Fin M → ℝ) → ℝ
  /-- `H` is strictly increasing. -/
  strictMono_H : StrictMono H
  /-- Each `h_i` is increasing in the componentwise order. -/
  monotone_h : ∀ i, Monotone (h i)
  /-- The set `S` of strategy profiles is compact. -/
  isCompact_pi : IsCompact (Set.univ.pi S)
  /-- The aggregator is continuous on `S`. -/
  continuousOn_aggregator :
    ContinuousOn (fun s : ι → Fin N → ℝ => H (∑ i, h i (s i))) (Set.univ.pi S)
  /-- Each payoff `π_i(s, t)` is upper semicontinuous on `S × T`. -/
  upperSemicontinuousOn_payoff : ∀ i, UpperSemicontinuousOn
    (fun p : (ι → Fin N → ℝ) × (Fin M → ℝ) => reducedPayoff i (p.1 i) (H (∑ j, h j (p.1 j))) p.2)
    (Set.univ.pi S ×ˢ T)
  /-- For each strategy `x ∈ S_i`, player `i`'s payoff when she plays `x` is continuous in the
  others' strategies and the parameter on `S × T`. -/
  continuousOn_payoff : ∀ i, ∀ x ∈ S i, ContinuousOn
    (fun p : (ι → Fin N → ℝ) × (Fin M → ℝ) =>
      reducedPayoff i x (H (∑ j, h j (Function.update p.1 i x j))) p.2)
    (Set.univ.pi S ×ˢ T)

/-- **Strictly increasing inner functions of an aggregative game.** An aggregative game has
strictly increasing inner functions when each `h_i : ℝ^N → ℝ` in its additively separable
aggregator `g(s) = H(∑ i, h_i(s_i))` is strictly increasing in the componentwise order: `x ≤ y`
and `x ≠ y` imply `h_i(x) < h_i(y)`. This extends to the product order the strict increase that
the source requires of its scalar functions `h_i : ℝ → ℝ`, and that the base structure relaxes.

Source: [D. Acemoglu and M. K. Jensen, *Aggregate comparative statics* (§2, Definition 1,
p. 29)][acemoglu2013aggregate]. -/
def AggregativeGame.HasStrictlyIncreasingInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N M : ℕ} (G : AggregativeGame ι N M) : Prop :=
  ∀ i, StrictMono (G.h i)

namespace AggregativeGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} (G : AggregativeGame ι N M)

-- The aggregator `g(s) = H(∑_i h_i(s_i))`.
def aggregator (s : ι → Fin N → ℝ) : ℝ :=
  G.H (∑ i, G.h i (s i))

-- Player `i`'s payoff `π_i(s, t) = Π_i(s_i, g(s), t)`.
def payoff (i : ι) (s : ι → Fin N → ℝ) (t : Fin M → ℝ) : ℝ :=
  G.reducedPayoff i (s i) (G.aggregator s) t

-- After player `i` switches to `x`, the aggregate is `H(h_i(x) + ∑_{j ≠ i} h_j(s_j))`.
theorem aggregator_update (s : ι → Fin N → ℝ) (i : ι) (x : Fin N → ℝ) :
    G.aggregator (Function.update s i x) = G.H (G.h i x + ∑ j ∈ univ.erase i, G.h j (s j)) := by
  rw [aggregator, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

-- Player `i`'s payoff after she switches to `x`.
theorem payoff_update (i : ι) (s : ι → Fin N → ℝ) (x : Fin N → ℝ) (t : Fin M → ℝ) :
    G.payoff i (Function.update s i x) t =
      G.reducedPayoff i x (G.H (G.h i x + ∑ j ∈ univ.erase i, G.h j (s j))) t := by
  rw [payoff, Function.update_self, aggregator_update]

-- Player `i`'s best replies `R_i(s_{-i}, t)` to the profile `s`: the strategies of `S_i` that
-- maximize her payoff when the others play as in `s`.
def bestReply (i : ι) (s : ι → Fin N → ℝ) (t : G.T) : Set (Fin N → ℝ) :=
  {x ∈ G.S i | ∀ x' ∈ G.S i,
    G.payoff i (Function.update s i x') t ≤ G.payoff i (Function.update s i x) t}

/-- **Equilibrium of an aggregative game.** In an aggregative game with strategy sets `S_i`,
aggregator `g` and reduced payoffs `Π_i`, a strategy profile `s*` is an equilibrium given a
parameter `t ∈ T` if `s*_i ∈ argmax_{s_i ∈ S_i} Π_i(s_i, g(s_i, s*_{-i}), t)` for every player `i`.

Source: D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior
81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2,
Definition 2 (p. 29). -/
def IsEquilibrium (t : G.T) (s : ι → Fin N → ℝ) : Prop :=
  ∀ i, s i ∈ G.S i ∧ ∀ x ∈ G.S i,
    G.reducedPayoff i x (G.aggregator (Function.update s i x)) t ≤
      G.reducedPayoff i (s i) (G.aggregator s) t

/-- **Equilibrium aggregate.** In an aggregative game with strategy sets `S_i`, aggregator `g`
and reduced payoffs `Π_i`, a real `Q` is an equilibrium aggregate given a parameter `t ∈ T` if
`Q = g(s*)` for an equilibrium `s*` given `t`, a strategy profile with
`s*_i ∈ argmax_{s_i ∈ S_i} Π_i(s_i, g(s_i, s*_{-i}), t)` for every player `i`.

Source: D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior
81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2,
after Definition 2 (p. 29). -/
def IsEquilibriumAggregate (t : G.T) (Q : ℝ) : Prop :=
  ∃ s, G.IsEquilibrium t s ∧ G.aggregator s = Q

/-- **Reduced best reply.** In an aggregative game with strategy sets `S_i`, aggregator
`g(s) = H(∑_j h_j(s_j))` and reduced payoffs `Π_i`, player `i`'s reduced best reply to a real `y`
given a parameter `t ∈ T` is empty unless `y` is a value `∑_{j ≠ i} h_j(s_j)` of the others'
aggregate, with `s_j ∈ S_j` for `j ≠ i`; it is then the set `R̃_i(y, t)` of the strategies
`s_i ∈ S_i` that maximize `Π_i(s_i, H(h_i(s_i) + y), t)` over `S_i`.

Source: D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior
81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2,
(2) (p. 29), which defines the reduced best replies by
`R_i(s_{-i}, t) = R̃_i(∑_{j ≠ i} h_j(s_j), t)`, `R_i(s_{-i}, t)` being player `i`'s best replies, at
the values of the others' aggregate; here they are empty at other reals. -/
def reducedBestReply (i : ι) (y : ℝ) (t : G.T) : Set (Fin N → ℝ) :=
  {x ∈ G.S i | (∃ s : ι → Fin N → ℝ, (∀ j, j ≠ i → s j ∈ G.S j) ∧
      ∑ j ∈ univ.erase i, G.h j (s j) = y) ∧
    ∀ x' ∈ G.S i,
      G.reducedPayoff i x' (G.H (G.h i x' + y)) t ≤ G.reducedPayoff i x (G.H (G.h i x + y)) t}

/-- **Backward reply correspondence.** In an aggregative game with strategy sets `S_i`, aggregator
`g(s) = H(∑_j h_j(s_j))` and reduced payoffs `Π_i`, player `i`'s backward reply to a real `Q`
given a parameter `t ∈ T` is the set `B_i(Q, t) = {s_i ∈ S_i : s_i ∈ R̃_i(H⁻¹(Q) - h_i(s_i), t)}`
of her best replies consistent with the aggregate `Q`. Here `H⁻¹(Q)` is the real `z` with
`H(z) = Q`, the set being empty if there is none, and `R̃_i(y, t)` is empty unless
`y = ∑_{j ≠ i} h_j(s_j)` for some `s_j ∈ S_j`, `j ≠ i`, and is then the set of the strategies
`x ∈ S_i` that maximize `Π_i(x, H(h_i(x) + y), t)` over `S_i`.

Source: D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior
81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2,
(3) (p. 30), for the aggregates `Q ∈ X = g(S)`; here at every real `Q`. -/
def backwardReply (i : ι) (Q : ℝ) (t : G.T) : Set (Fin N → ℝ) :=
  {x ∈ G.S i | ∃ z, G.H z = Q ∧ x ∈ G.reducedBestReply i (z - G.h i x) t}

/-- **Aggregate backward reply correspondence.** In an aggregative game with strategy sets `S_i`,
aggregator `g(s) = H(∑_j h_j(s_j))` and reduced payoffs `Π_i`, the aggregate backward reply to a
real `Q` given a parameter `t ∈ T` is the set `Z(Q, t) = {g(s) : s_i ∈ B_i(Q, t) for all i}`. Here
`B_i(Q, t) = {s_i ∈ S_i : s_i ∈ R̃_i(H⁻¹(Q) - h_i(s_i), t)}` is player `i`'s backward reply, where
`H⁻¹(Q)` is the real `z` with `H(z) = Q`, the set being empty if there is none, and `R̃_i(y, t)` is
empty unless `y = ∑_{j ≠ i} h_j(s_j)` for some `s_j ∈ S_j`, `j ≠ i`, and is then the set of the
strategies `x ∈ S_i` that maximize `Π_i(x, H(h_i(x) + y), t)` over `S_i`.

Source: D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior
81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2,
(4) (p. 30), for the aggregates `Q ∈ X = g(S)`; here at every real `Q`. -/
def aggregateBackwardReply (Q : ℝ) (t : G.T) : Set ℝ :=
  {q | ∃ s : ι → Fin N → ℝ, (∀ i, s i ∈ G.backwardReply i Q t) ∧ G.aggregator s = q}

-- A profile is an equilibrium exactly when each player's strategy is a best reply to it.
theorem isEquilibrium_iff_forall_mem_bestReply (t : G.T) (s : ι → Fin N → ℝ) :
    G.IsEquilibrium t s ↔ ∀ i, s i ∈ G.bestReply i s t := by
  simp only [IsEquilibrium, bestReply, payoff, Set.mem_ofPred_eq, Function.update_self,
    Function.update_eq_self]

-- Player `i`'s best replies to strategies `s_j ∈ S_j` of the others depend on them only through
-- `∑_{j ≠ i} h_j(s_j)`.
theorem bestReply_eq_reducedBestReply (i : ι) {s : ι → Fin N → ℝ}
    (hs : ∀ j, j ≠ i → s j ∈ G.S j) (t : G.T) :
    G.bestReply i s t = G.reducedBestReply i (∑ j ∈ univ.erase i, G.h j (s j)) t := by
  ext x
  simp only [bestReply, reducedBestReply, payoff_update, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, ⟨s, hs, rfl⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

-- As `H` is injective, the real `z` with `H(z) = g(s)` is `∑_j h_j(s_j)`.
theorem eq_sum_of_H_eq_aggregator {z : ℝ} {s : ι → Fin N → ℝ} (hz : G.H z = G.aggregator s) :
    z = ∑ j, G.h j (s j) :=
  G.strictMono_H.injective hz

-- Player `i`'s backward replies to `Q` are her best replies to strategies `s_j ∈ S_j` of the
-- others that give, with them, the aggregate `Q`.
theorem mem_backwardReply_iff (i : ι) (Q : ℝ) (t : G.T) (x : Fin N → ℝ) :
    x ∈ G.backwardReply i Q t ↔ ∃ s : ι → Fin N → ℝ, (∀ j, j ≠ i → s j ∈ G.S j) ∧
      G.aggregator (Function.update s i x) = Q ∧ x ∈ G.bestReply i s t := by
  constructor
  · rintro ⟨-, z, hz, hx⟩
    obtain ⟨s, hs, hsum⟩ := hx.2.1
    refine ⟨s, hs, ?_, ?_⟩
    · rw [aggregator_update, hsum, add_sub_cancel, hz]
    · rw [G.bestReply_eq_reducedBestReply i hs, hsum]
      exact hx
  · rintro ⟨s, hs, hQ, hx⟩
    rw [G.bestReply_eq_reducedBestReply i hs] at hx
    refine ⟨hx.1, G.h i x + ∑ j ∈ univ.erase i, G.h j (s j), ?_, ?_⟩
    · rw [← aggregator_update, hQ]
    · rwa [add_sub_cancel_left]

-- Player `i`'s strategy in `s` is a backward reply to the aggregate `g(s)` exactly when it is a
-- best reply to `s`, when the others' strategies are in their strategy sets.
theorem mem_backwardReply_aggregator_iff (i : ι) {s : ι → Fin N → ℝ}
    (hs : ∀ j, j ≠ i → s j ∈ G.S j) (t : G.T) :
    s i ∈ G.backwardReply i (G.aggregator s) t ↔ s i ∈ G.bestReply i s t := by
  rw [G.bestReply_eq_reducedBestReply i hs]
  constructor
  · rintro ⟨-, z, hz, hmem⟩
    rwa [G.eq_sum_of_H_eq_aggregator hz, ← add_sum_erase _ _ (mem_univ i),
      add_sub_cancel_left] at hmem
  · intro hmem
    refine ⟨hmem.1, ∑ j, G.h j (s j), rfl, ?_⟩
    rwa [← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]

-- A real `Q` is an equilibrium aggregate exactly when `Q ∈ Z(Q, t)`.
theorem isEquilibriumAggregate_iff_mem_aggregateBackwardReply (t : G.T) (Q : ℝ) :
    G.IsEquilibriumAggregate t Q ↔ Q ∈ G.aggregateBackwardReply Q t := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hS : ∀ j, s j ∈ G.S j := fun j => (hs j).1
    rw [isEquilibrium_iff_forall_mem_bestReply] at hs
    exact ⟨s, fun i => (G.mem_backwardReply_aggregator_iff i (fun j _ => hS j) t).2 (hs i), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hS : ∀ j, s j ∈ G.S j := fun j => (hs j).1
    refine ⟨s, (G.isEquilibrium_iff_forall_mem_bestReply t s).2 fun i => ?_, rfl⟩
    exact (G.mem_backwardReply_aggregator_iff i (fun j _ => hS j) t).1 (hs i)

-- The strategic game of an aggregative game at a parameter `t`, when its strategy sets are
-- nonempty: player `i`'s strategies are the points of `S_i`, and her payoff is `π_i(·, t)`.
def toStrategicGame (t : G.T) (hS : ∀ i, (G.S i).Nonempty) :
    StrategicGame ι fun i => G.S i where
  payoff i σ := G.payoff i (fun j => σ j) t
  strategy_nonempty i := (hS i).to_subtype

-- The equilibria at `t` are the Nash equilibria of the strategic game at `t`.
theorem isNash_toStrategicGame_iff (t : G.T) (hS : ∀ i, (G.S i).Nonempty) (σ : ∀ i, G.S i) :
    (G.toStrategicGame t hS).IsNash σ ↔ G.IsEquilibrium t fun j => σ j := by
  have key : ∀ i (a : G.S i), (fun j => (Function.update σ i a j : Fin N → ℝ)) =
      Function.update (fun j => (σ j : Fin N → ℝ)) i a := fun i a => by
    funext j
    exact Function.apply_update (fun _ => Subtype.val) σ i a j
  simp only [StrategicGame.IsNash, StrategicGame.IsBestResponse, toStrategicGame, payoff, key,
    IsEquilibrium, Function.update_self, Function.update_eq_self]
  constructor
  · intro h i
    exact ⟨(σ i).2, fun x hx => h i ⟨x, hx⟩⟩
  · intro h i a
    exact (h i).2 a a.2

end AggregativeGame

/-- **Game with strategic substitutes.** A game with strategy sets `S_i ⊆ ℝ^N`, a set `T ⊆ ℝ^M`
of parameters and payoffs `π_i(s_i, s_{-i}, t)`, `ℝ^N` being ordered componentwise, has strategic
substitutes if each `S_i` is a lattice, containing the componentwise maximum `s_i ∨ s_i'` and
minimum `s_i ∧ s_i'` of any two of its points, and, for each player `i` and parameter `t ∈ T`,
the payoff `π_i` is supermodular in `s_i`, the difference
`π_i(s_i ∨ s_i', s_{-i}, t) - π_i(s_i, s_{-i}, t)` being at least
`π_i(s_i', s_{-i}, t) - π_i(s_i ∧ s_i', s_{-i}, t)` for all `s_i, s_i' ∈ S_i` and
`s_{-i} ∈ S_{-i}`, and has decreasing differences in `s_i` and `s_{-i}`: for `s_i > s_i'` in `S_i`,
the difference `π_i(s_i, s_{-i}, t) - π_i(s_i', s_{-i}, t)` is nonincreasing in `s_{-i} ∈ S_{-i}`,
ordered componentwise.

Source: introduced here, for the games with strategic substitutes of D. Acemoglu and M. K.
Jensen, "Aggregate comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in
the author's copy posted by the MIT Department of Economics), Section 3, Definition 3 and the
paragraph after it (p. 30), which are stated there for finitely many players. -/
def HasStrategicSubstitutes {ι : Type*} [DecidableEq ι] {N M : ℕ} (S : ι → Set (Fin N → ℝ))
    (T : Set (Fin M → ℝ)) (π : ι → (ι → Fin N → ℝ) → (Fin M → ℝ) → ℝ) : Prop :=
  (∀ i, IsSublattice (S i)) ∧
  (∀ i, ∀ t ∈ T, ∀ s ∈ Set.univ.pi S, ∀ x ∈ S i, ∀ x' ∈ S i,
    π i (Function.update s i x') t - π i (Function.update s i (x ⊓ x')) t ≤
      π i (Function.update s i (x ⊔ x')) t - π i (Function.update s i x) t) ∧
  (∀ i, ∀ t ∈ T, ∀ x ∈ S i, ∀ x' ∈ S i, x' < x →
    ∀ s ∈ Set.univ.pi S, ∀ s' ∈ Set.univ.pi S, (∀ j, j ≠ i → s j ≤ s' j) →
      π i (Function.update s' i x) t - π i (Function.update s' i x') t ≤
        π i (Function.update s i x) t - π i (Function.update s i x') t)

end MathlibExt.GameTheory
