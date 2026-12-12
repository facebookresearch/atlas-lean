# A quadratic reset bound for aperiodic automata

Let $A$ be a synchronizing complete deterministic automaton on $n\ge 1$ states over a finite nonempty alphabet. Assume $A$ is aperiodic: for every state $q$, word $w$, and integer $k\ge 1$, if reading $w$ successively $k$ times brings $q$ back to itself, then reading $w$ once already fixes $q$. Then $A$ has a reset word of length at most $n(n-1)/2$.

## Depends on

- [Synchronizing automata and reset words](../synchronizing-automata-and-reset-words.md)

## Sources

- A. N. Trahtman, [*The Černý conjecture for aperiodic automata*](https://doi.org/10.46298/dmtcs.395), *Discrete Mathematics & Theoretical Computer Science* 9(2), 2007, pp. 3–10, Theorem 10 and its first proof sentence. The theorem characterizes the existence of a state reachable from every state by the existence of a reset word within this bound; the state reached by any reset word gives the hypothesis used here.
- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, §2, item B2: the word-action definition of aperiodicity and this formulation of the bound.
