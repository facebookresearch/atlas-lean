# A freezing cellular automaton with uncomputable limit value and freezing time

There is a freezing cellular automaton for which no algorithm computes, from a computable configuration, the limit state of the origin, nor the time at which the origin stops changing.

**Theorem (Ollinger and Theyssier).** There is a [freezing](freezing-cellular-automata.md) cellular automaton $F$ such that neither its limit value problem $\mathrm{LIMIT}_F$ nor its freezing time problem $\mathrm{TIME}_F$ is computable ([the limit value and freezing time problems](limit-value-and-freezing-time-problems.md)).

The automaton of the proof is one-dimensional. It is the automaton $F_M$ that the proof of the [reachability theorem](cylinder-reachability-of-freezing-cellular.md) builds from a two-counter machine $M_u$ whose halting problem on a given input is undecidable, and its halting state $h$ never changes once a cell is in it. That proof reduces the halting of $M_u$ on an input to reaching $h$ at the origin from a cylinder, and for each such cylinder there is a canonical computable, ultimately constant, configuration $c$ from which $F_M^\omega(c)_0=h$ exactly when $h$ is reachable from the cylinder. So $\mathrm{LIMIT}_{F_M}$ is not computable, and neither is $\mathrm{TIME}_{F_M}$, since the two problems determine each other for freezing automata.

## Depends on

- [Freezing cellular automata](freezing-cellular-automata.md)
- [The limit value and freezing time problems](limit-value-and-freezing-time-problems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The limit value and the freezing time determine each other for freezing automata](limit-value-and-freezing-time-are-equivalent.md)
- [Two-counter machines are universal](../../counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Theorem 7 and its proof, Section 5, p. 25, with Theorem 5 and its proof, the automaton $F_M$ and Lemmas 3 and 4 it uses, Section 4.
