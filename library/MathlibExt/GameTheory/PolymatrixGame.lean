/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NormalForm
public import MathlibExt.GameTheory.PayoffGeometry

/-!
# Polymatrix games

A polymatrix game has a set of players `ι`, a strategy set `S i` for each player `i` and, for
each ordered pair `(i, j)` of distinct players, a real cost matrix `C i j` indexed by
`S i × S j`. With finitely many players, the cost of player `i` at a strategy profile `s` is the
sum over the other players `j` of `C i j (s i) (s j)`: every player plays a separate two-player
game against each other player and pays the sum of the costs. The game is symmetric when the
two players of every pair bear the same cost, `C i j a b = C j i b a`.

A polymatrix game with two players is a bimatrix game: its two cost matrices are, up to sign and
transposition, the payoff matrices of the two players, and, when the strategy sets are finite, its
mixed Nash equilibria are the Nash equilibria of that bimatrix game.

## Main definitions and results

* `PolymatrixGame`, `PolymatrixGame.cost`: polymatrix games and the costs of their players.
* `PolymatrixGame.IsSymmetric`: symmetric polymatrix games.
* `PolymatrixGame.toStrategicGame`: a polymatrix game with nonempty strategy sets as a strategic
  game whose payoffs are the negated costs.
* `PolymatrixGame.bimatrixEquiv`: two-player polymatrix games correspond to pairs of payoff
  matrices.
* `PolymatrixGame.neg_cost_fin_two`: the negated costs of a two-player polymatrix game are the
  entries of these payoff matrices.
* `MixedNashExistence.isMixedNash_fin_two_iff_isBimatrixNash`: the mixed Nash equilibria of a
  finite two-player game are the Nash equilibria of the bimatrix game of its payoffs.
* `PolymatrixGame.isMixedNash_iff_isBimatrixNash`: the mixed Nash equilibria of a two-player
  polymatrix game with finite strategy sets are the Nash equilibria of its bimatrix game.

## Implementation notes

Janovskaja defines polymatrix games for `n` players with finitely many strategies each and with
payoffs: the payoff of player `i` is the sum over `j ≠ i` of entries of matrices `A^{ij}`. Here
the matrices hold costs, the negatives of those payoffs, the strategy sets are arbitrary types,
and finitely many players are needed only to form the costs. The cost matrices are indexed by
ordered pairs of distinct players only, so a game carries no diagonal entries. Mixed Nash
equilibria of the cost game are those of the game whose payoffs are the negated costs.

## References

* [E. B. Janovskaja, *Equilibrium points in polymatrix games* (p. 381)][janovskaja1968polymatrix]
* [Y. Cai and C. Daskalakis, *On minmax theorems for multiplayer games*
  (§§2 and 4)][cai2011minmax]
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity

/-- **Polymatrix game.** A polymatrix game with players $\iota$ and a strategy set $S_i$ for each
player $i$ gives, for every ordered pair $(i, j)$ of distinct players, a cost matrix
$C_{ij} : S_i \times S_j \to \mathbb{R}$: the number $C_{ij}(a, b)$ is the cost to player $i$ of
its interaction with player $j$ when $i$ plays $a$ and $j$ plays $b$. The player set and the
strategy sets are arbitrary.

Source: introduced here, for the polymatrix games of
[E. B. Janovskaja, *Equilibrium points in polymatrix games* (p. 381)][janovskaja1968polymatrix],
which are defined there for $n$ players with finitely many strategies each and with payoffs, the
negatives of the costs here. -/
structure PolymatrixGame (ι : Type*) (S : ι → Type*) where
  /-- For distinct players $i \ne j$, a strategy $a$ of $i$ and a strategy $b$ of $j$,
  `costMatrix i j h a b` is the cost $C_{ij}(a, b)$ to player $i$ of its interaction with player
  $j$; `h` is the proof that $i \ne j$. -/
  costMatrix : ∀ i j : ι, i ≠ j → S i → S j → ℝ

namespace PolymatrixGame

variable {ι : Type*} {S : ι → Type*}

/-- **Cost of a player in a polymatrix game.** In a polymatrix game with finitely many players
$\iota$, strategy sets $S_i$ and cost matrices $C_{ij}$ for distinct players $i \ne j$, the cost
of player $i$ at the strategy profile $s = (s_j)_{j \in \iota}$ is
$\sum_{j \ne i} C_{ij}(s_i, s_j)$, the sum over the players other than $i$; it is $0$ when $i$
is the only player.

Source: [E. B. Janovskaja, *Equilibrium points in polymatrix games*
(p. 381)][janovskaja1968polymatrix], where this sum, formed from payoff matrices, is the payoff
of player $i$. -/
def cost [Fintype ι] [DecidableEq ι] (G : PolymatrixGame ι S) (i : ι) (s : ∀ j, S j) : ℝ :=
  ∑ j : {j : ι // j ≠ i}, G.costMatrix i j (Ne.symm j.2) (s i) (s j)

-- The cost as a sum over all players, with the term of player `i` itself set to `0`.
theorem cost_eq_sum_dite [Fintype ι] [DecidableEq ι] (G : PolymatrixGame ι S) (i : ι)
    (s : ∀ j, S j) :
    G.cost i s = ∑ j, if h : i = j then 0 else G.costMatrix i j h (s i) (s j) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [↓reduceDIte, zero_add, cost]
  exact Finset.sum_congr rfl fun j _ => by simp [Ne.symm j.2]

/-- **Symmetric polymatrix game.** A polymatrix game with players $\iota$, strategy sets $S_i$ and
cost matrices $C_{ij}$ for distinct players $i \ne j$ is symmetric if
$C_{ij}(a, b) = C_{ji}(b, a)$ for all distinct players $i$ and $j$ and all strategies $a \in S_i$
and $b \in S_j$: the interaction of any two players costs both of them the same.

Source: [Y. Cai and C. Daskalakis, *On minmax theorems for multiplayer games*
(§4)][cai2011minmax], where this condition, for payoff matrices on the edges of a graph, defines
the coordination polymatrix games. -/
def IsSymmetric (G : PolymatrixGame ι S) : Prop :=
  ∀ (i j : ι) (h : i ≠ j) (a : S i) (b : S j),
    G.costMatrix i j h a b = G.costMatrix j i h.symm b a

/-- **A polymatrix game as a strategic game.** The strategic game of a polymatrix game with
finitely many players $\iota$, nonempty strategy sets $S_i$ and cost matrices $C_{ij}$ for
distinct players $i \ne j$ has the same players and strategy sets, and the payoff of player $i$
at a strategy profile $s$ is minus its cost, $-\sum_{j \ne i} C_{ij}(s_i, s_j)$.

Source: introduced here. -/
def toStrategicGame [Fintype ι] [DecidableEq ι] (G : PolymatrixGame ι S)
    (h : ∀ i, Nonempty (S i)) : StrategicGame ι S :=
  StrategicGame.ofCost G.cost h

@[simp]
theorem toStrategicGame_payoff [Fintype ι] [DecidableEq ι] (G : PolymatrixGame ι S)
    (h : ∀ i, Nonempty (S i)) (i : ι) (s : ∀ j, S j) :
    (G.toStrategicGame h).payoff i s = -G.cost i s :=
  rfl

/-- **Cost preservation in the strategic game of a polymatrix game.** Consider a polymatrix game
with finitely many players $\iota$, nonempty strategy sets $S_i$ and cost matrices $C_{ij}$ for
distinct players $i \ne j$, and its strategic game, in which the payoff of player $i$ at a
strategy profile $s$ is $-\sum_{j \ne i} C_{ij}(s_i, s_j)$. For every player $i$ and every
strategy profile $s$, the cost of $i$ at $s$ in the strategic game, defined as minus its payoff
there, is $\sum_{j \ne i} C_{ij}(s_i, s_j)$, its cost in the polymatrix game.

Source: derived here, as the cost-preservation corollary of `StrategicGame.cost_ofCost` for
`PolymatrixGame.toStrategicGame`. -/
@[simp]
theorem cost_toStrategicGame [Fintype ι] [DecidableEq ι] (G : PolymatrixGame ι S)
    (h : ∀ i, Nonempty (S i)) : (G.toStrategicGame h).cost = G.cost :=
  StrategicGame.cost_ofCost G.cost h

section TwoPlayers

variable {S : Fin 2 → Type*}

/-- **Two-player polymatrix games as bimatrix games.** For two players $0$ and $1$ with strategy
sets $S_0$ and $S_1$, a polymatrix game, given by cost matrices $C_{01}$ on $S_0 \times S_1$ and
$C_{10}$ on $S_1 \times S_0$, corresponds to the pair $(A, B)$ of real matrices on
$S_0 \times S_1$ with $A(a, b) = -C_{01}(a, b)$ and $B(a, b) = -C_{10}(b, a)$, the payoff
matrices of the two players of a bimatrix game, and every such pair comes from exactly one
two-player polymatrix game.

Source: introduced here. -/
def bimatrixEquiv : PolymatrixGame (Fin 2) S ≃ (S 0 → S 1 → ℝ) × (S 0 → S 1 → ℝ) where
  toFun G := (fun a b => -G.costMatrix 0 1 (by decide) a b,
    fun a b => -G.costMatrix 1 0 (by decide) b a)
  invFun AB := ⟨fun i j => match i, j with
    | 0, 0 => fun h => absurd rfl h
    | 0, 1 => fun _ a b => -AB.1 a b
    | 1, 0 => fun _ b a => -AB.2 a b
    | 1, 1 => fun h => absurd rfl h⟩
  left_inv G := by
    obtain ⟨C⟩ := G
    simp only [PolymatrixGame.mk.injEq]
    funext i j h a b
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact neg_neg _
    · exact neg_neg _
    · exact absurd rfl h
  right_inv AB := Prod.ext (funext₂ fun _ _ => neg_neg _) (funext₂ fun _ _ => neg_neg _)

/-- **Costs in a two-player polymatrix game.** In a polymatrix game with two players $0$ and $1$,
strategy sets $S_0$ and $S_1$ and cost matrices $C_{01}$ and $C_{10}$, let
$A(a, b) = -C_{01}(a, b)$ and $B(a, b) = -C_{10}(b, a)$ for $a \in S_0$ and $b \in S_1$. At
every strategy profile $s = (s_0, s_1)$, minus the cost of player $0$ is $A(s_0, s_1)$ and minus
the cost of player $1$ is $B(s_0, s_1)$, the payoffs of the two players at $s$ in the bimatrix
game with payoff matrices $A$ and $B$.

Source: derived here. -/
theorem neg_cost_fin_two (G : PolymatrixGame (Fin 2) S) (s : ∀ j, S j) :
    -G.cost 0 s = (bimatrixEquiv G).1 (s 0) (s 1) ∧
      -G.cost 1 s = (bimatrixEquiv G).2 (s 0) (s 1) := by
  simp [cost_eq_sum_dite, Fin.sum_univ_two, bimatrixEquiv]

end TwoPlayers

end PolymatrixGame

namespace MixedNashExistence

/-- **Two-player mixed Nash equilibria are bimatrix Nash equilibria.** Consider a game with two
players $0$ and $1$, finite strategy sets $S_0$ and $S_1$, and real payoffs $u_0(a, b)$ and
$u_1(a, b)$ to the two players at each strategy profile $(a, b) \in S_0 \times S_1$. A profile
$\sigma = (\sigma_0, \sigma_1)$ of independent mixed strategies is a mixed Nash equilibrium,
that is no player raises its expected payoff by switching alone to another mixed strategy, if and
only if $(\sigma_0, \sigma_1)$ is a Nash equilibrium of the bimatrix game with payoff matrices
$A(a, b) = u_0(a, b)$ and $B(a, b) = u_1(a, b)$, that is
$x^{\mathsf T} A \sigma_1 \le \sigma_0^{\mathsf T} A \sigma_1$ for every mixed strategy $x$
of player $0$ and $\sigma_0^{\mathsf T} B y \le \sigma_0^{\mathsf T} B \sigma_1$ for every
mixed strategy $y$ of player $1$.

Source: derived here. -/
theorem isMixedNash_fin_two_iff_isBimatrixNash {S : Fin 2 → Type*} [∀ j, Fintype (S j)]
    (u : Fin 2 → (∀ j, S j) → ℝ) (σ : ∀ j, StdSimplex ℝ (S j)) :
    IsMixedNash u σ ↔
      LemkeHowsonWanted.IsBimatrixNash (fun a b => u 0 ((piFinTwoEquiv S).symm (a, b)))
        (fun a b => u 1 ((piFinTwoEquiv S).symm (a, b))) (σ 0) (σ 1) := by
  simp only [IsMixedNash, LemkeHowsonWanted.IsBimatrixNash, Fin.forall_fin_two,
    expectedPayoff_fin_two, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

end MixedNashExistence

namespace PolymatrixGame

variable {S : Fin 2 → Type*}

/-- **Mixed Nash equilibria of a two-player polymatrix game.** Consider a polymatrix game with two
players $0$ and $1$, finite strategy sets $S_0$ and $S_1$ and cost matrices $C_{01}$ and
$C_{10}$, and its bimatrix game, with payoff matrices $A(a, b) = -C_{01}(a, b)$ and
$B(a, b) = -C_{10}(b, a)$ for $a \in S_0$ and $b \in S_1$. A profile
$\sigma = (\sigma_0, \sigma_1)$ of independent mixed strategies is a mixed Nash equilibrium of
the game whose payoffs are the negated costs, that is no player lowers its expected cost by
switching alone to another mixed strategy, if and only if $(\sigma_0, \sigma_1)$ is a Nash
equilibrium of the bimatrix game $(A, B)$, that is
$x^{\mathsf T} A \sigma_1 \le \sigma_0^{\mathsf T} A \sigma_1$ for every mixed strategy $x$
of player $0$ and $\sigma_0^{\mathsf T} B y \le \sigma_0^{\mathsf T} B \sigma_1$ for every
mixed strategy $y$ of player $1$.

Source: derived here. -/
theorem isMixedNash_iff_isBimatrixNash [∀ j, Fintype (S j)] (G : PolymatrixGame (Fin 2) S)
    (σ : ∀ j, StdSimplex ℝ (S j)) :
    MixedNashExistence.IsMixedNash (fun i s => -G.cost i s) σ ↔
      LemkeHowsonWanted.IsBimatrixNash (bimatrixEquiv G).1 (bimatrixEquiv G).2 (σ 0) (σ 1) := by
  rw [MixedNashExistence.isMixedNash_fin_two_iff_isBimatrixNash]
  have hA : (fun a b => -G.cost 0 ((piFinTwoEquiv S).symm (a, b))) = (bimatrixEquiv G).1 := by
    funext a b
    simpa using (neg_cost_fin_two G ((piFinTwoEquiv S).symm (a, b))).1
  have hB : (fun a b => -G.cost 1 ((piFinTwoEquiv S).symm (a, b))) = (bimatrixEquiv G).2 := by
    funext a b
    simpa using (neg_cost_fin_two G ((piFinTwoEquiv S).symm (a, b))).2
  rw [hA, hB]

end PolymatrixGame

end MathlibExt.GameTheory
