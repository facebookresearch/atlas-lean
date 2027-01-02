# Parameterized model checking of rendezvous–broadcast systems with a controller

**Theorem (Aminof, Rubin, Spegni and Zuleger).** Consider the [parameterized model-checking problem](parameterized-model-checking-problem.md) for [RB-systems with a controller](controllers-and-asymmetric-broadcast.md): given two [RB-templates](rb-systems.md) $P_C$ and $P$, with their number $k$ and rendezvous actions with their numbers of participants, and a specification $W$, decide whether every execution of a non-controller process of the matching kind, that is, every infinite (respectively finite) member of $\mathrm{exec}(P_C \cup P^\infty)$, belongs to $W$.

1. For specifications of infinite executions given by nondeterministic [Büchi automata](../../emptiness-of-b-chi-automata/mem-language-iff.md) or by [LTL formulas](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md), the problem is undecidable: no multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) it.
2. For specifications of finite executions given by [nondeterministic finite automata](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md) or by LTLf formulas, the problem is decidable.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)
- [The parameterized model-checking problem for rendezvous–broadcast systems](parameterized-model-checking-problem.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A controller and asymmetric broadcast are equally powerful](controller-and-asymmetric-broadcast-are-equivalent.md)
- [Parameterized model checking of asymmetric-broadcast systems](asymmetric-broadcast-model-checking.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §3.5, Theorem 3.11 and its proof, pp. 27:17–27:18.
