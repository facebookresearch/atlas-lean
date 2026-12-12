# The binary probability MDP of a goal POMDP

Let $P$ be a finite goal POMDP with state set $S$, action set $A$, observation set $\Omega$, initial belief $b_0$ and absorbing goal $g$. A distinguished observation is emitted with certainty at $g$ and never elsewhere. Write $T(s,a,s')$ for the transition probability and $O(s',a,o)$ for the probability of observing $o$ after action $a$ ends at $s'$.

The *binary probability MDP* $D(P)$ has the same actions and represents a belief by a binary vector $z\in\{0,1\}^{S}$. Its initial vector indicates the positive entries of $b_0$; its goal is the indicator of $\{g\}$. For action $a$ and observation $o$, put

$$
\tau^{ao}_{s',s}=O(s',a,o)T(s,a,s'),\qquad Z^{ao}(z)_{s'}=\mathbf 1\{(\tau^{ao}z)_{s'}>0\}.
$$

From $z$, action $a$ chooses uniformly among the observations $o$ with $\tau^{ao}z\ne 0$ and moves to $Z^{ao}(z)$ for the chosen observation. The all-zero vector is unreachable. The uniform choice is among enabled *observations*, not among distinct successor vectors.

## Depends on

- [Finite POMDPs](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)
- [Markov decision process](../../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section II.B (goal POMDPs) and Section IV.B, Definition 7.
