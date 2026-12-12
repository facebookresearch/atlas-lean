# Week 13: Improvement paths and congestion games

If each move strictly helps the player who makes it, can play wander forever? In a finite game with a potential, no: every path of strict improvements stops, and where it stops is a pure Nash equilibrium. This unit proves that, shows that it is exactly the right condition, applies it to congestion games through Rosenthal's potential, and marks the boundaries: moves that are not strict, ties, and global optimality.

## Learning objectives

After this unit you can:

1. define improvement paths, maximal improvement paths and the finite improvement property;
2. prove that in a finite game with a generalized ordinal potential every strict improvement path is finite, and the last profile of every maximal one is a pure Nash equilibrium, from every starting profile;
3. prove the converse: the finite improvement property gives a generalized ordinal potential;
4. compute Rosenthal's potential in a congestion game and follow an improvement path to an equilibrium;
5. give counterexamples for unrestricted or tied moves and for "the equilibrium reached minimizes the potential".

## Prerequisites

- Week 12: exact, ordinal and generalized ordinal potentials.
- Week 1: pure Nash equilibrium.

## Lesson

### Improvement paths

An **improvement step** is a unilateral pair $s \to s' = (b, s_{-i})$ with $u_i(s') > u_i(s)$: it *strictly* improves the mover. An **improvement path** is a sequence of improvement steps. It is **maximal** if it is finite and cannot be extended: its last profile admits no improvement step. A game has the **finite improvement property** (FIP) if every improvement path is finite; equivalently, the reverse improvement relation is well founded.

**Observation.** The last profile of a maximal improvement path is a pure Nash equilibrium, since "no improvement step" says exactly that no unilateral deviation strictly helps (week 1).

**Theorem.** (i) In a finite game with a generalized ordinal potential (in particular an ordinal or exact potential), every improvement path is finite. Consequently, from every starting profile, *any* rule that keeps choosing improvement steps while one exists (best-reply moves, any better-reply moves, in any order) stops after finitely many steps at a pure Nash equilibrium. (ii) Conversely, a finite game with the FIP has a generalized ordinal potential. (Monderer and Shapley, Lemma 2.3 for (i) in the ordinal case and Lemma 2.5 for the equivalence with generalized ordinal potentials; the remark on p. 129 before Theorem 2.4 for the role of improvement paths.)

*Proof.* (i) Along an improvement path the potential strictly increases, so no profile repeats; there are finitely many profiles, so the path is finite. A rule that extends the path while it can therefore produces a maximal path, whose last profile is an equilibrium by the observation.
(ii) With the FIP there is no improvement cycle (going round it forever would be an infinite path). For each $x$ let $\Phi(x)$ be the number of profiles $z \ne x$ from which some improvement path leads to $x$. If $x \to y$ is an improvement step, every such $z$ for $x$ also reaches $y$, and so does $x$ itself; and $y$ does not reach $x$ (no cycle), so $y$ is not counted for $x$. Hence $\Phi(y) > \Phi(x)$. ∎

In cost form the same holds with improvement meaning a strict *decrease* of the mover's cost and the potential decreasing.

### What strictness buys: ties can cycle

**Example (constant game).** All payoffs are 0 in a 2 × 2 game. Every profile is a pure equilibrium and $\Phi = 0$ is an exact potential. Yet the sequence (T, L) → (B, L) → (B, R) → (T, R) → (T, L) → … consists of *best-reply* moves (each player's new action is a best reply, since all actions tie), it alternates players, it never becomes stationary, and it is periodic. The theorem is not contradicted: none of these moves is an improvement step. So "best-reply dynamics terminate" is true for strict improvements, and false for moves that merely keep a best reply among ties.

### Congestion games and Rosenthal's potential

A **congestion game** has a finite set of resources $E$; each player $i$ chooses a subset of resources from a nonempty finite family $\mathcal{A}_i$ (the empty subset is allowed); resource $e$ used by $k$ players costs each of them $c_e(k)$; a player's cost is the sum over the resources she uses. Write $n_e(s)$ for the number of users of $e$ at profile $s$.

**Theorem (Rosenthal).** $\Psi(s) = \sum_{e \in E} \sum_{k = 1}^{n_e(s)} c_e(k)$ is an exact potential in cost form: when player $i$ switches from $S$ to $S'$, her cost and $\Psi$ change by the same amount. (Rosenthal 1973, p. 66, display (\*); Monderer and Shapley, §3, Theorem 3.1 and formula (3.2).)

*Proof.* Resources in both $S$ and $S'$, or in neither, keep their counts. A resource in $S'$ but not $S$ gains one user, adding the term $c_e(n_e + 1)$ to $\Psi$ and exactly that amount to $i$'s cost. A resource in $S$ but not $S'$ loses one user, removing $c_e(n_e)$ from both. ∎

The argument uses that a resource's cost depends only on how many players use it, the same for every user. This course makes no claim for models in which users have different weights or resource costs depend on who uses them.

### Local, not global

A maximal improvement path stops at a *local* optimum of the potential (no unilateral move improves it), not necessarily a global one. In the common-payoff game $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ the payoff is an exact potential; (B, R) with potential 1 is a pure equilibrium where every improvement path started at (B, R) stops at once, although (T, L) has potential 2.

## Worked example: a two-resource congestion game

Resources 1 and 2 with $c_1(1) = 2$, $c_1(2) = 5$ and $c_2(1) = 1$, $c_2(2) = 4$. Player A chooses $\{1\}$ or $\{2\}$; player B chooses $\{2\}$ or $\{1, 2\}$.

| A \ B | $\{2\}$ | $\{1, 2\}$ |
| --- | --- | --- |
| $\{1\}$ | costs (2, 1); $\Psi = 2 + 1 = 3$ | costs (5, 6); $\Psi = 2 + 5 + 1 = 8$ |
| $\{2\}$ | costs (4, 4); $\Psi = 1 + 4 = 5$ | costs (4, 6); $\Psi = 2 + 1 + 4 = 7$ |

Check one cell: at ($\{2\}$, $\{1, 2\}$), resource 1 has one user (B) and resource 2 has two (A and B), so A pays $c_2(2) = 4$ and B pays $c_1(1) + c_2(2) = 2 + 4 = 6$, and $\Psi = c_1(1) + c_2(1) + c_2(2) = 2 + 1 + 4 = 7$.

Improvement path from ($\{2\}$, $\{1, 2\}$): B switches to $\{2\}$, her cost $6 \to 4$ and $\Psi$ $7 \to 5$ (both $-2$); then A switches to $\{1\}$, her cost $4 \to 2$ and $\Psi$ $5 \to 3$ (both $-2$). At ($\{1\}$, $\{2\}$) A's alternative costs 4 > 2 and B's costs $c_1(2) + c_2(1) = 5 + 1 = 6 > 1$: a strict pure equilibrium. The path is $7 \to 5 \to 3$.

## Exercises

**A1.** In the worked example, check that $\Psi$ changes by A's cost change for both of A's possible moves.

**A2.** In the constant 2 × 2 game, list all improvement steps.

**B1.** In the worked example, start at ($\{1\}$, $\{1, 2\}$). Give every maximal improvement path and its end.

**B2.** In the common-payoff game $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$, find all maximal improvement paths from (T, R) and from (B, L).

**B3.** Matching pennies (week 7): show that it has an infinite improvement path, and conclude that it has no generalized ordinal potential.

**C1.** Prove that in a finite game with the FIP, from every starting profile there is a maximal improvement path, and that every maximal improvement path ends at a pure Nash equilibrium. Why is "from every starting profile" stronger than "there is a pure equilibrium"?

**C2.** Show that in a finite game, a function $\Phi$ that strictly increases along every improvement step is a generalized ordinal potential, and that it need not preserve ties. Use week 12, C2.

## Solutions

**A1.** With B at $\{2\}$: A from $\{1\}$ to $\{2\}$ changes her cost $2 \to 4$ ($+2$) and $\Psi$ $3 \to 5$ ($+2$). With B at $\{1, 2\}$: A from $\{1\}$ to $\{2\}$ changes her cost $5 \to 4$ ($-1$) and $\Psi$ $8 \to 7$ ($-1$). The reverse moves have the opposite signs.

**A2.** None: every unilateral move leaves the mover's payoff at 0, so no move strictly improves.

**B1.** At ($\{1\}$, $\{1, 2\}$) costs are (5, 6). A's move to $\{2\}$ gives 4 < 5: improvement, to ($\{2\}$, $\{1, 2\}$) with $\Psi = 7$. B's move to $\{2\}$ gives 1 < 6: improvement, to ($\{1\}$, $\{2\}$) with $\Psi = 3$, the equilibrium. From ($\{2\}$, $\{1, 2\}$) A's only move would return to cost 5 > 4, not an improvement; B's move to $\{2\}$ is the path of the worked example. So the maximal paths are $8 \to 3$ and $8 \to 7 \to 5 \to 3$, both ending at ($\{1\}$, $\{2\}$).

**B2.** From (T, R) (payoff 0): row to B gives 1, column to L gives 2; both improve. (B, R) is terminal (both moves give 0 < 1); (T, L) is terminal. Paths: (T, R) → (B, R) and (T, R) → (T, L). From (B, L) (payoff 0): row to T gives 2, column to R gives 1: paths (B, L) → (T, L) and (B, L) → (B, R). The paths ending at (B, R) stop at potential 1 < 2.

**B3.** Row wants to match, column wants to mismatch. (H, H) → (H, T) is column's move from $-1$ to $1$; (H, T) → (T, T) is row's move from $-1$ to $1$; (T, T) → (T, H) is column's; (T, H) → (H, H) is row's. Each step improves its mover by 2, and repeating the cycle gives an infinite improvement path. By (i) of the theorem there is no generalized ordinal potential.

**C1.** Start anywhere and extend by improvement steps while possible; by the FIP this stops, giving a maximal path, whose end is an equilibrium by the observation. "From every start" says that decentralized improvement, from any initial play and with any tie-breaking among improving moves, reaches an equilibrium; mere existence of an equilibrium (true in many games without the FIP) promises nothing about where improving play goes.

**C2.** The defining implication of a generalized ordinal potential is exactly "an improvement step strictly increases $\Phi$". In week 12, C2, $\Phi = 1$ at (T, L) and 0 elsewhere works. The column player's move between (T, L) and (T, R) is a tie for her (she always gets 0), yet $\Phi$ changes from 1 to 0: ties are not preserved, and indeed no ordinal potential exists for that game.

## Sources

- Dov Monderer and Lloyd S. Shapley, *Games and Economic Behavior* 14 (1996): Lemma 2.3, Lemma 2.5, the remark on p. 129 before Theorem 2.4, and §3, Theorem 3.1 with formula (3.2).
- Robert W. Rosenthal, *International Journal of Game Theory* 2 (1973), 65–67, p. 66, display (\*).

## Library pointers

- [Improving move](../potential-games/improving-move.md), [finite exact potential games have no infinite improvement path](../potential-games/no-infinite-improvement-path.md), [well-founded improvement](../potential-games/well-founded-improving-move.md), [improvement paths in exact potential games](../potential-games/improvement-paths-in-exact-potential-games/README.md) including [a maximal improvement path ends at Nash](../potential-games/improvement-paths-in-exact-potential-games/maximal-improvement-path-ends-at-nash.md), [generalized ordinal potentials give the finite improvement property](../potential-games/potential-game-characterizations/generalized-ordinal-potentials-give-the-finite-improvement-property.md).
- [Congestion game](../potential-games/congestion-game.md), [Rosenthal's potential](../potential-games/potential.md), [Rosenthal's potential is exact](../potential-games/is-exact-potential-potential.md), [potential minimisers are pure Nash equilibria](../potential-games/pure-nash-of-min-potential.md).
- Lean names: `MathlibExt.GameTheory.PotentialGame.ImprovingMove`, `MathlibExt.GameTheory.PotentialGame.IsExactPotential.wellFounded_improvingMove`, [`maximal_improvement_path_last_is_nash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/PotentialGamesImprovement.lean#L122), `MathlibExt.GameTheory.PotentialGame.CongestionGame.isExactPotential_potential`.

- [`neutralPlay_add_four`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L209), [`neutralPlay_ne_succ`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L223), [`neutralPlay_isBestResponse`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L232), [`cost_table`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L276), [`potential_strictPath`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L311), [`isPureNash_iff`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L332), [`coord_local_not_global`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/CongestionAndNeutralMoves.lean#L471).

- [`hasFIP_iff_wellFounded`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/OrdinalPotentialCycles.lean#L260), [`exists_reflTransGen_isPureNash_of_hasFIP`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/OrdinalPotentialCycles.lean#L327).
