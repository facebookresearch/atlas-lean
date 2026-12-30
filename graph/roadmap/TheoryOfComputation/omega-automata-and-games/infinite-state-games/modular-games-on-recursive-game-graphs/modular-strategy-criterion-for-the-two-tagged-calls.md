# Modular strategy criterion for the two tagged calls

Let $P_1,P_2$ be pushdown automata with finite state sets and stack alphabets over a
common finite alphabet $\Sigma=\{\sigma_1,\ldots,\sigma_n\}$. Write $L_i$ for the
finite words accepted by $P_i$ by final state, and $P$ for their [tagged sum](tagged-sum-of-two-final-state-pushdown-automata.md)
with three distinct fresh letters $a_1,a_2,\sharp$.

Use the arena and activation-local memory of [modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md),
but the finite terminal winning condition below. Each vertex label is one letter,
represented by its singleton set of atomic propositions.

- The main entry $e_{in}$, labelled $\sharp$, belongs to player 1, who chooses between
  $u_1$ and $u_2$ with labels $a_1$ and $a_2$. Each $u_i$ also belongs to player 1
  and has just one move, to the same call $(b,e_m)$, labelled $\sharp$. The box $b$
  calls the only other module $m$. Neither module has any exits.
- Player 0 controls all nodes of $m$. Its entry $e_m$ has label $\sharp$.
  There is one node $v_j$ labelled $\sigma_j$ for each letter, and a sink $s$ labelled
  $\sharp$. From $e_m$ and each $v_j$ there is a move to every letter node and to $s$,
  including the self-loop at each letter node. There are no other moves. The sink is
  not a module exit: reaching it ends play without a return or another choice.

A modular strategy for player 0 chooses a legal successor wherever player 0 has a move,
using only the current activation's history from its entry. It sees neither the caller's
history nor the state or stack of $P$. The stack of $P$ is independent of the game's call stack.
A play is maximal, possibly infinite. The word of a finite play includes the sink label:

$$
\sharp a_i\sharp\sharp w\sharp,\qquad w\in\Sigma^*.
$$

Here $w$ spells the visited letter nodes in order. The direct move from $e_m$ to $s$
gives $w=\varepsilon$, even if $\Sigma$ is empty. Player 0 wins under a strategy when
every conforming play ends at $s$ and its word is accepted by $P$ by final state.
An infinite play loses.

**Theorem.** The construction of this game is effective. Player 0 has a winning modular
strategy if and only if $L_1\cap L_2\ne\varnothing$.

## Expansion

Specify the terminal winning condition separately from the infinite-word game, and
state both directions of the equivalence for strategies with fresh local memory on entry.

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Tagged sum of two final-state pushdown automata](tagged-sum-of-two-final-state-pushdown-automata.md)
- [Language accepted by final state](../../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/accepts-by-final-state.md)

## Proof depends on

None.

## Sources

- Derived here: the equivalence for the finite terminal game with the modified tagged automaton.
- Context only: I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161 (2014), 260–274, doi:10.4204/EPTCS.161.22, <https://arxiv.org/abs/1408.5969v1>, §2, pp. 263–264 (possibly finite plays and winning strategies), and §3, pp. 264–265 (pushdown games and the construction before Theorem 1, Figure 2) (not read; unverified).
