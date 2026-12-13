# A common unit shift preserves one-hole simulation computations

Let $\mathcal A_M$ be the [simulation automaton](three-counter-simulation-automaton.md) of a two-counter machine with control states $Q$. Let $q,r\in Q$, let $v,w\in\mathbb N^3$, and let $K$ be a finite tree over the automaton's ranked alphabet with exactly one hole. Write $K[c]$ for filling the hole with configuration $c$, and $\Rightarrow^*$ for zero or more rewrites in $\mathcal A_M$. With $e=(1,1,1)$, the following implication holds:

$$
(q,v)\Rightarrow^* K[(r,w)]
\quad\Longrightarrow\quad
(q,v+e)\Rightarrow^* K[(r,w+e)].
$$

The context $K$ is the same on both sides; only the initial vector and the vector at the hole are shifted.

## Depends on

- [The three-counter simulation automaton](three-counter-simulation-automaton.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §2, pp. 102–103 (contexts and substitution); §6, p. 114, proof of Theorem 2, Observation 3.
