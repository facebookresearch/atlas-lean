# Nilpotency and spreading states on the one-sided shift

Let $A$ be a finite alphabet and $F:A^{\mathbb N}\to A^{\mathbb N}$ a cellular automaton. Write $q^\omega$ for the configuration identically equal to $q\in A$. A state $q$ is *quiescent* if $F(q^\omega)=q^\omega$. The automaton is *nilpotent* if there is a quiescent state $q$ such that for each $c\in A^{\mathbb N}$ there is $n\in\mathbb N$ with $F^n(c)=q^\omega$.

For a local neighborhood containing sites $0$ and $1$, a state $s$ is *spreading* if the local rule outputs $s$ whenever any input is $s$.

## Depends on

- [Local rules on the one-sided full shift](one-sided-local-rules.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §3.1, definitions immediately before Propositions 3 and 4.
