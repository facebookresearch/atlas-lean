# Non-sensitivity is equivalent to arbitrarily large blocking patterns

Let $F$ be a cellular automaton on the full configuration space $S^{\mathbb Z^d}$ over a finite alphabet $S$, using the product metric. A finite pattern $w$ on $K\subseteq\mathbb Z^d$ protects a translate $B$ of the integer box $[0,m]^d$ contained in $K$ if every pair of configurations matching $w$ on $K$ has the same restriction to $B$ after each iterate $F^t$, including $t=0$.

The automaton is not sensitive to initial conditions if and only if it has such a pattern for arbitrarily large $m$. The pattern and its support may depend on $m$. This criterion does not require the witnessing patterns to extend one another or to single out one equicontinuous point.

## Depends on

- [Cellular automata on the integer lattice](../cellular-automata-on-z-d.md)
- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)

## Sources

- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), Definition 4 and Lemma 1.
