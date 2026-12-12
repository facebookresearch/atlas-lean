# The zero-test checker recognizes equality with the offset

In the [simulation automaton](three-counter-simulation-automaton.md) of any two-counter machine, fix $i\in\{1,2\}$ and arbitrary $s_1,s_2,\ell\in\mathbb N$. From the checking state $E_i$ with vector $(s_1,s_2,\ell)$, equality $s_i=\ell$ holds if and only if there are $n,j\in\mathbb N$ and a computation

$$
(E_i,(s_1,s_2,\ell))\ \Rightarrow^*\ \gamma^n((E_i,(j,j,j)))\ \Rightarrow\ \gamma^n(\alpha).
$$

Here $\gamma^n$ denotes $n$ nested unary nodes, possibly none. The machine's zero-test rule sends the original vector to this checker; it tests the chosen counter, not whether both represented counters are zero.

## Depends on

- [The three-counter simulation automaton and its checking states](three-counter-simulation-automaton.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, p. 114, proof of Theorem 2 (zero-test rule and Observation 2).
