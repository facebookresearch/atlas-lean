# Finite winning trees for teams with private observations

In a concurrent reachability game, a team can force a win exactly when it has a finite winning tree, provided each team move leaves only finitely many possible next states. The opposing players' observations do not affect this criterion.

Let $I$ be a finite nonempty set of players and $B\subseteq I$ a team. Let $S$ be a countable set of states with initial state $s_0$, $A$ a nonempty countable set of actions, and $F\subseteq S$ the target. At each step the players act simultaneously. A joint action $a\in A^I$ at state $s$ gives the next state $\delta(s,a)$, where $\delta:S\times A^I\to S$ is total. For every $s\in S$ and team move $b\in A^B$, assume that the set

$$
N(s,b)=\{\delta(s,a):a\in A^I,\ a|_B=b\}
$$

is finite.

A history is a nonempty finite sequence of states starting at $s_0$ in which each step is possible under some joint action. Each player $i\in I$ has an observation map $o_i:S\to O_i$ into a set $O_i$. The player's view of a history is the word obtained by applying $o_i$ to each state in order. A local strategy chooses an action for each view. The team forces a win if some tuple of local strategies for $B$ makes the play visit $F$ against every tuple of local strategies for $I\setminus B$.

A *finite winning tree* is a finite set of histories containing $(s_0)$ and closed under nonempty prefixes. A child extends a history by one state, and a leaf has no children in the tree. The tree must satisfy the following conditions:

- A history is a leaf exactly when its last state lies in $F$.
- Each nonleaf history $h$ ending in $s$ carries a team move $b_h$. Its children are exactly the histories obtained by appending one state from $N(s,b_h)$ to $h$.
- For each $i\in B$, any two nonleaves $h,k$ with the same view for $i$ satisfy $b_h(i)=b_k(i)$.

**Theorem.** The team forces a win if and only if a finite winning tree exists. This equivalence holds for every choice of the observation maps outside $B$, with the same tree condition. If $s_0\in F$, the one-node tree suffices. An empty side has just one tuple of strategies, the empty tuple.

## Depends on

- [Concurrent Game](../../../../Logic/temporal-logic/strategy-logic/concurrent-game.md)
- [Track](../../../../Logic/temporal-logic/strategy-logic/track-2.md)
- [Strategy](../../../../Logic/temporal-logic/strategy-logic/strategy-2.md)
- [Profile](../../../../Logic/temporal-logic/strategy-logic/profile.md)
- [Play](../../../../Logic/temporal-logic/strategy-logic/play.md)

## Proof depends on

- [Play succ](../../../../Logic/temporal-logic/strategy-logic/play-succ.md)
- [Kőnig's lemma for inverse systems](../../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Expansion

The remaining prerequisites are local strategies on observation words, finite labelled trees of histories and a uniform bound on the first visit time for a winning strategy tuple.

## Sources

- ATLAS, `library/CSLibExt/Logics/StrategyLogic.lean`, `Cslib.Logic.StrategyLogic.ConcurrentGame` and its `Track`, `Strategy`, `Profile` and `play`, for the concurrent game and play conventions only. The finite winning tree criterion and independence from the opponents' observations are derived here.
