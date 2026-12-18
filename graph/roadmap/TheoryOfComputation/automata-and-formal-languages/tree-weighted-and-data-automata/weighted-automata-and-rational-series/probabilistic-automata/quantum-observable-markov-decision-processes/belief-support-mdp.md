# The belief-support MDP of a classical goal POMDP

A finite *goal POMDP* has nonempty finite sets of hidden states $S$, actions $A$ and observations
$\Omega$, transition probabilities $T(s'\mid s,a)$, observation probabilities $O(o\mid s',a)$
after the transition, and an initial distribution $b_0$ on $S$. In place of rewards it has a
goal $g\in S$ and a distinguished observation $o_g$. For each action $a$,

$$
T(g\mid g,a)=1,\qquad O(o_g\mid g,a)=1,\qquad O(o_g\mid s,a)=0\quad(s\ne g).
$$

The agent tracks a belief $b$, its conditional distribution on $S$. The goal belief is the point
mass at $g$. The *belief-support MDP* keeps only the nonempty set of states of positive belief.
Its states are the nonempty subsets of $S$, its actions are $A$, its start is
$\{s:b_0(s)>0\}$ and its goal is $\{g\}$.

From support $U$ under action $a$, form one candidate successor per observation:

$$
F(U,a,o)=\left\{s'\in S: O(o\mid s',a)\sum_{s\in U}T(s'\mid s,a)>0\right\}.
$$

Choose uniformly among the observations $o$ for which $F(U,a,o)$ is nonempty, and move to
$F(U,a,o)$. This assigns equal weights to the eligible observations, not to the distinct sets
that they produce.

## Depends on

- [Finite POMDPs](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)
- [Markov decision process](../../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §II.B, equations (3)–(6) and the goal POMDP on pp. 3–4; §IV.B, Definition 7, equations (61)–(63), p. 10.
