# Deterministic state complexity upper bound for a language operation

Let $f$ be an $m$-ary language operation that takes regular languages to regular languages. Write $\mathrm{sc}(L)$ for the number of states in the smallest complete deterministic finite automaton accepting $L$. A function $g:\mathbb N^m\to\mathbb N$ is a *deterministic state complexity upper bound* for $f$ if, for every choice of regular input languages $L_1,\ldots,L_m$,

$$
\mathrm{sc}\bigl(f(L_1,\ldots,L_m)\bigr)
\leq g\bigl(\mathrm{sc}(L_1),\ldots,\mathrm{sc}(L_m)\bigr).
$$

An upper bound need not be attained: the definition asks only for an automaton for the output with at most this many states.

## Depends on

- [Deterministic state complexity of a regular language](state-complexity-of-a-language.md)

## Proof depends on

None.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, “Descriptional Complexity of Finite Automata – Selected Highlights”, *Fundamenta Informaticae* 191 (2024), 231–237, [Definition 4.1, pp. 234–235](https://arxiv.org/pdf/2301.03708v4#page=4), and the distinction from precise worst-case state complexity immediately following it.
