# Limit configurations from computable configurations are Δ⁰₂

For a convergent cellular automaton started on a computable configuration, the set of cells whose limit state is a given state is in the class $\Delta^0_2$ of the arithmetical hierarchy, and for a freezing automaton it is recursively enumerable or co-recursively enumerable when the state is minimal or maximal.

**Theorem (Ollinger and Theyssier).** Let $F$ be a [convergent](convergent-cellular-automata.md) cellular automaton on $Q^{\mathbb Z^d}$, let $c$ be a computable configuration, let $q\in Q$, and put

$$
\chi_q(F^\omega(c))=\{z\in\mathbb Z^d: F^\omega(c)_z=q\},
$$

a set of cells read as a set of natural numbers through a computable bijection between $\mathbb Z^d$ and $\mathbb N$. Then $\chi_q(F^\omega(c))$ is in the arithmetical class $\Delta^0_2$. If moreover $F$ is [freezing](freezing-cellular-automata.md) for a partial order $\preceq$ on $Q$, then $\chi_q(F^\omega(c))$ is recursively enumerable when $q$ is $\preceq$-minimal, and co-recursively enumerable when $q$ is $\preceq$-maximal.

The proof writes the set both as $\{z:\exists t_0\,\forall t\ge t_0\;F^t(c)_z=q\}$ and as $\{z:\forall t\,\exists t'\;F^{t+t'}(c)_z=q\}$. For a freezing automaton it is $\{z:\exists t\;F^t(c)_z=q\}$ when $q$ is minimal and $\{z:\forall t\;F^t(c)_z=q\}$ when $q$ is maximal.

## Depends on

- [Convergent cellular automata](convergent-cellular-automata.md)
- [Freezing cellular automata](freezing-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [The class Δₙ of the arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Proposition 9 and its proof, Section 5, p. 25.
