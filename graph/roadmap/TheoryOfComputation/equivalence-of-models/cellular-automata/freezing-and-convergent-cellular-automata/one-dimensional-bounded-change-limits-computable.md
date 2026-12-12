# One-dimensional bounded-change automata have computable limits from computable configurations

In dimension one, a bounded-change cellular automaton started on a computable configuration converges to a computable configuration.

**Theorem (Ollinger and Theyssier, argument due to G. Richard).** Let $F$ be a one-dimensional [bounded-change](bounded-change-cellular-automata.md) cellular automaton on $Q^{\mathbb Z}$; it is [convergent](convergent-cellular-automata.md). For every computable configuration $c\in Q^{\mathbb Z}$, the limit configuration $F^\omega(c)$ is computable.

The proof first groups cells into blocks to reduce to radius $1$. Let $\lambda(z)$ be the number of times the state of cell $z$ changes along the orbit of $c$. Given $z\le z'$ with $\lambda(z)$ and $\lambda(z')$, one runs the orbit until $z$ and $z'$ have made all their changes, after which the states of $F^\omega(c)$ on $[z,z']$ follow from a bounded number of further steps. The algorithm for $F^\omega(c)_z$ uses finitely many constants that depend on $c$: the largest numbers of changes that occur arbitrarily far to the left and to the right, and positions beyond which they bound the numbers of changes. These constants need not be computable from $c$.

The bound on the number of changes is needed: a one-dimensional [convergent automaton can have an uncomputable limit](convergent-automaton-with-uncomputable-limit.md) from a computable configuration.

## Depends on

- [Bounded-change cellular automata](bounded-change-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Theorem 8, its proof and footnote (iv), Section 5.1, p. 26, and Fact 2, Section 2, p. 9 (bounded-change automata are convergent).
