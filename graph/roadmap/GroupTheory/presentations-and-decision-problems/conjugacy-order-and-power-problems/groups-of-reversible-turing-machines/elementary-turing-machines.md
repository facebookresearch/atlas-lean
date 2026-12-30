# Elementary Machines

Let $\Sigma$ be a finite alphabet, $Q$ a finite set of states and $\Gamma$ an additive abelian group of sites with decidable equality. Consider [Reversible Machines](reversible-turing-machine-group.md) acting on a tape $x:\Gamma\to\Sigma$, a state $q\in Q$ and a head position $h\in\Gamma$. In each direction a local rule reads the state and a fixed finite window of the tape and determines the next state, head displacement and replacement pattern for a fixed finite write window. Both windows are relative to the old head position $h$; all other cells keep their symbols.

The *elementary machines* form the smallest subgroup containing both the [Local Permutations](local-permutations.md), which never move the head, and the [Finite State Machines](reversible-finite-state-automata.md), which never change the tape. This does not assert that every reversible machine is elementary. If $\Sigma$ or $Q$ is empty, there are no configurations and the subgroup is trivial.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176 (Definition 2.1, p. 6, Definitions 3.1 and 3.3, p. 16, and Definition 3.9, p. 18)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf) for sites $\mathbb Z^d$ and positive alphabet and state sizes. The general site group and arbitrary finite types are the convention of this definition.
