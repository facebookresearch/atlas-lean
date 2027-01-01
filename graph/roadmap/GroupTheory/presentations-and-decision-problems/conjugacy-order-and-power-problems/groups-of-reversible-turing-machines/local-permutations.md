# Local Permutations

Let $\Sigma$ be a finite alphabet, $Q$ a finite set of states and $\Gamma$ an additive abelian group of sites with decidable equality. In [Reversible Machines](reversible-turing-machine-group.md), a machine and its inverse each use a local rule: the state and the symbols in a fixed finite read window determine the new state, displacement and symbols to write in a fixed finite write window. Both windows are relative to the old head position. The rest of the tape is unchanged.

The *local permutations* form the subgroup of those reversible machines that preserve the head position on every configuration. Thus a tape $x:\Gamma\to\Sigma$, state $q\in Q$ and head position $h\in\Gamma$ may be sent to a different tape and state, but the head remains at $h$. If $\Sigma$ or $Q$ is empty, this condition is vacuous and the subgroup is trivial.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176 (Definition 2.1, p. 6, and Definition 3.1 and the following paragraph, p. 16)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf) for sites $\mathbb Z^d$ and positive alphabet and state sizes. The general site group and arbitrary finite types are the convention of this definition.
