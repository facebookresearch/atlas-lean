# Support of a classical belief update

Let $b$ be a belief of a finite goal POMDP and let $z$ be a binary vector with $z_s=1$ exactly when $b_s>0$. Fix an action $a$ and an observation $o$, and use the matrix $\tau^{ao}$ and binary update $Z^{ao}$ of the binary probability MDP.

The observation is enabled at $z$ if and only if its probability $\lVert\tau^{ao}b\rVert_1$ at $b$ is positive. When it is positive, the updated belief $b'=\tau^{ao}b/\lVert\tau^{ao}b\rVert_1$ satisfies

$$
Z^{ao}(z)_s=1\quad\Longleftrightarrow\quad b'_s>0\qquad(s\in S),
$$

where $S$ is the state set. No normalized belief is assigned to a zero-probability observation.

## Depends on

- [The binary probability MDP of a goal POMDP](binary-probability-mdp.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.B, Lemma 11, with the belief update of Section II.B.
