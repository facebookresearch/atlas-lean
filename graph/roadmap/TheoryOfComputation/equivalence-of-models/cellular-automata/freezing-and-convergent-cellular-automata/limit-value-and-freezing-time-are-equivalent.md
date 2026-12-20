# The limit value and the freezing time determine each other for freezing automata

For a freezing cellular automaton, the limit state of a cell is its state at its freezing time, and the freezing time is the first time the cell is in its limit state, so each of the two problems can be computed from the other.

**Lemma (Ollinger and Theyssier).** Let $F$ be a [freezing](freezing-cellular-automata.md) cellular automaton on $Q^{\mathbb Z^d}$; it is [convergent](convergent-cellular-automata.md). For every configuration $c$,

$$
F^\omega(c)_0=F^{\tau(c,0)}(c)_0\qquad\text{and}\qquad\tau(c,0)=\min\{t\in\mathbb N: F^t(c)_0=F^\omega(c)_0\}.
$$

Consequently the [limit value problem and the freezing time problem](limit-value-and-freezing-time-problems.md) of $F$ are Turing equivalent: an algorithm that may query either one computes the other. In particular $\mathrm{LIMIT}_F$ is computable if and only if $\mathrm{TIME}_F$ is.

The first identity holds for every convergent automaton, by the definition of the freezing time. The second uses freezing: along an orbit the state of a cell only moves down a partial order, so once the cell has left a state it never returns to it.

## Depends on

- [Freezing cellular automata](freezing-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [The limit value and freezing time problems](limit-value-and-freezing-time-problems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Remark 1, Section 5, p. 25, and Fact 2, Section 2, p. 9 (freezing automata are convergent).
