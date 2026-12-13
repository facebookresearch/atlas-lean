# The decrement checker recognizes a nonnegative counter difference

In the [simulation automaton](three-counter-simulation-automaton.md) of any two-counter machine, fix $i\in\{1,2\}$ and arbitrary $s_1,s_2,\ell\in\mathbb N$. From the checking state $P_i$ with vector $(s_1,s_2,\ell)$, the inequality $\ell\le s_i$ holds if and only if there are $n,j\in\mathbb N$ and a computation

$$
(P_i,(s_1,s_2,\ell))\ \Rightarrow^*\ \gamma^n((P_i,(j,j,j)))\ \Rightarrow\ \gamma^n(\alpha).
$$

Here $\gamma^n$ denotes $n$ nested unary nodes; $n=0$ is allowed. The test is **nonstrict** on the vector the checker receives. The decrement rule sends the updated vector, so this is the positive-counter test on the machine configuration *before* the decrement.

## Depends on

- [The three-counter simulation automaton and its checking states](three-counter-simulation-automaton.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, proof of Theorem 2, pp. 113–114 (decrement rule and Observation 1).
