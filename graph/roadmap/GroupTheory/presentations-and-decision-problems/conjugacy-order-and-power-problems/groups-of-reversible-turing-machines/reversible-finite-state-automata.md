# Finite State Machines

Let $\Sigma$ be a finite alphabet, $Q$ a finite set of states and $\Gamma$ an additive abelian group of sites with decidable equality. In [Reversible Machines](reversible-turing-machine-group.md), both a machine and its inverse act by local rules. Each rule reads the state and a fixed finite window of the tape to determine the next state, the displacement and the pattern written in a fixed finite window. Both windows are relative to the old head position, and no other cells are changed.

The *reversible finite-state automata* form the subgroup that preserves the entire tape. For every configuration consisting of a tape $x:\Gamma\to\Sigma$, state $q\in Q$ and head position $h\in\Gamma$, the output tape must equal $x$ at every site. Neither the state nor the head position is required to stay fixed. If $\Sigma$ or $Q$ is empty, this condition is vacuous and the subgroup is trivial.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176 (Definition 2.1, p. 6, and Definition 3.3, p. 16)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf) for sites $\mathbb Z^d$ and positive alphabet and state sizes. The general site group and arbitrary finite types are the convention of this definition.
