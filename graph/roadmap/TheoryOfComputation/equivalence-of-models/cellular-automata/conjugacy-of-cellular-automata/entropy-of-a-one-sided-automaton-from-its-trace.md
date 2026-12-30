# The entropy of a one-sided automaton of radius r is the growth rate of its trace of width r

Let $F$ be a one-sided [cellular automaton](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) on $A^{\mathbb N}$ whose neighborhood lies in $\{0, \dots, r\}$ for some $r \ge 1$. For $n \ge 1$ its *trace* of width $n$ is the set $\tau_n(F)$ of the sequences $\bigl(F^i(c)|_{[0, n)}\bigr)_{i \in \mathbb N}$ of words in $A^n$, for $c \in A^{\mathbb N}$, and $p_t(\tau_n(F))$ is the number of distinct initial segments of length $t$ of its elements. Then the topological entropy of $F$ is

$$
h(A^{\mathbb N}, F) = \lim_{t \to \infty} \frac1t \log_2 p_t(\tau_r(F)).
$$

## Expansion

A good expansion adds, from a settling source, a page for the identity $p_t(\tau_{r+1}(F)) = |A| \, p_t(\tau_r(F))$ for an automaton whose neighborhood lies in $\{0, \dots, r\}$, which the source states without proof before this proposition (p. 5).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)

## Proof depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md): the definition of the entropy.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Proposition 2 and the paragraph before it, with the definition of trace subshifts (p. 5).
