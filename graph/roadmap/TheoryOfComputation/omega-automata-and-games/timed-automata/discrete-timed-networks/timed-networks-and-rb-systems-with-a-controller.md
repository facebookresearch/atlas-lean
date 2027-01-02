# Timed networks with a controller reduce to rendezvous–broadcast systems with a controller, and back

**Theorem (Aminof, Rubin, Spegni and Zuleger).** For each of the four [specification formalisms](parameterized-model-checking-problem.md), the parameterized model-checking problem for [discrete timed networks with a controller](discrete-timed-networks.md) and the parameterized model-checking problem for [RB-systems with a controller](controllers-and-asymmetric-broadcast.md), both about the executions of a non-controller process and both with specifications in that formalism, each reduce to the other by a [polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md). Here a process template is measured by its number of states plus its number of edges, a timed-network template as on its page, with the constants of its clock predicates written in unary, a specification automaton, which the source treats like a transition system, by its number of states plus its number of transitions, and an LTL or LTLf formula by its number of symbols. So lower and upper bounds on the combined complexity, the program complexity (for a fixed specification) and the specification complexity (for fixed templates) of one problem transfer to the other.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Discrete timed networks](discrete-timed-networks.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)
- [The parameterized model-checking problem for rendezvous–broadcast systems](parameterized-model-checking-problem.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §4, Theorem 4.6 and its proof sketch, p. 27:24, with Lemma 4.3, p. 27:21, and Lemma 4.4, pp. 27:22–27:24; §2.1, p. 27:6, §2.2, p. 27:7, §2.3, p. 27:8, and Definition 4.1, p. 27:19 (sizes); §3.4, p. 27:12 (combined, program and specification complexity).
