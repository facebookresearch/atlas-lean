# Careful cooperative rational synthesis with common resources

In careful cooperative rational synthesis, players move a token on a finite graph whose edges change shared integer resources;
the question is whether some strategy profile is a Nash equilibrium for players who also insist that no resource ever goes
negative, and whose play keeps the resources nonnegative and meets a global specification.

**Games.** A *multi-player arena* $G = (S, (S_1 \uplus \cdots \uplus S_n), s_0, \{1, \dots, n\}, E, AP, \lambda)$ has a finite set $S$ of states
partitioned among $n$ players, an initial state $s_0$, an edge relation $E \subseteq S \times S$ and a labeling $\lambda : S \to 2^{AP}$ by
atomic propositions. The arena data specify a binary relation $E$, with no requirement that every state have a successor.
Plays are infinite paths from $s_0$; histories are finite prefixes of such plays. A strategy of player $i$ chooses a successor
of the last state at each history ending in $S_i$.

**Outcomes and payoffs.** For the payoff and solution definitions below, assume as in §2.1 that **every strategy profile**
$\tau$ has exactly one compatible infinite play from $s_0$. Denote that play by $\langle\tau\rangle$. This assumption
applies both to the proposed profile and to every profile obtained by changing one player's strategy. For an objective
$\Omega_i$ (a set of plays), player $i$'s payoff at $\tau$ is $1$ if $\langle\tau\rangle\in\Omega_i$ and $0$ if
$\langle\tau\rangle\notin\Omega_i$. Neither case assigns a payoff to a finite path ending at a dead end.

**Resources.** A cost function $c : E \to \mathbb{Z}^k$, encoded in binary, describes the effect of each edge on $k$ common resources,
all starting at $0$. The *multi-energy objective* $\mathrm{En}(G)$ is the set of plays along which every prefix has total cost in
$\mathbb{N}^k$, so that no resource ever drops below $0$.

**Problem.** Under the outcome assumption above, given $G$, $c$, objectives $\Omega_1, \dots, \Omega_n$ and a global specification $\Omega$, a profile $\sigma$ is a solution of
*careful cooperative rational synthesis* if

$$
\langle \sigma \rangle \in \mathrm{En}(G) \cap \Omega
$$

and, for every player $i$ and every strategy $\sigma'_i$ of player $i$, if the outcome of $(\sigma_{-i}, \sigma'_i)$ lies in
$\Omega_i \cap \mathrm{En}(G)$, then $\langle \sigma \rangle \in \Omega_i$. A deviation thus counts only if it also keeps the resources
nonnegative. The problem asks whether a solution exists. Objectives are given in [linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md).
A *reachability objective* for a target set $T\subseteq S$ consists of the plays that visit some state of $T$ at least once.
For instance, $\Diamond p$ asks for a state labeled $p$. When states are labeled by their own names, reaching either of two
states $W_2,W'_2$ is expressed by $\Diamond(W_2\lor W'_2)$.

If a unilateral deviation reaches a dead end and has no infinite outcome, the assumption for this test fails. Applying the
test in that case is an [unresolved obligation for the guarded reachability reduction](infinite-outcomes-for-guard-game-deviations.md),
not a reason to drop the deviation from the quantifier.

## Depends on

- [Binary relation as a set of ordered pairs](../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read in [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1): §§2.1–2.4, pp. 5–7 (multi-player arenas, plays and strategies, objectives and payoffs, LTL and multi-energy objectives, Nash equilibria, and careful cooperative rational synthesis); §3.2, p. 9, the two winning sinks for Player 2.
