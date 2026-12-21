# Halting from a finite cellular automaton configuration

Let $(T,t)$ be a [cellular automaton](cellular-automaton.md) with default state $\square$ and final states $F\subseteq T$, and let $\mathbf a$ be a [finite configuration](cellular-automaton-finite-configuration.md). Write $\tau$ for the [finite-configuration update](cellular-automaton-finite-update.md).

The cellular automaton halts from $\mathbf a$ if there exists $k\in\{0,1,2,\ldots\}$ such that $\tau^k(\mathbf a)$ contains a symbol of $F$, with $\tau^0(\mathbf a)=\mathbf a$.

## Depends on

- [Cellular automaton with a default state and final states](cellular-automaton.md)
- [Finite configuration of a cellular automaton](cellular-automaton-finite-configuration.md)
- [Update of a finite cellular automaton configuration](cellular-automaton-finite-update.md)

## Proof depends on

None.

## Sources

- P. Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, https://doi.org/10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2, Section 2.
