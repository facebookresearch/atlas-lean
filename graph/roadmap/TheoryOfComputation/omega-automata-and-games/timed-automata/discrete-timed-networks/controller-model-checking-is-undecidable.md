# Parameterized model checking of discrete timed networks with a controller is undecidable

**Theorem (Aminof, Rubin, Spegni and Zuleger).** Consider the [parameterized model-checking problem](parameterized-model-checking-problem.md) for [discrete timed networks with a controller](discrete-timed-networks.md): given timed-network templates $T_C$ for the controller and $T$ for the other processes, with the same atomic propositions $AP$, clock predicates $CP$, number $k$ and rendezvous actions with their numbers of participants, and a specification $W$ of a set of words over $2^{AP \cup CP}$, decide whether every execution of a non-controller process of the matching kind, in networks with any number of processes, belongs to $W$.

1. For specifications of infinite executions given by nondeterministic [Büchi automata](../../emptiness-of-b-chi-automata/mem-language-iff.md) or by [LTL formulas](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md), the problem is undecidable: no multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) it.
2. For specifications of finite executions given by [nondeterministic finite automata](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md) or by LTLf formulas, the problem is decidable.

## Depends on

- [Discrete timed networks](discrete-timed-networks.md)
- [The parameterized model-checking problem for rendezvous–broadcast systems](parameterized-model-checking-problem.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Timed networks with a controller reduce to rendezvous–broadcast systems with a controller, and back](timed-networks-and-rb-systems-with-a-controller.md)
- [Parameterized model checking of rendezvous–broadcast systems with a controller](controller-model-checking.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Without a controller the problem is decidable (§1, p. 27:2). With the constants of clock predicates written in unary, it is PSPACE-complete for specifications of finite executions given by nondeterministic finite automata or LTLf formulas, PSPACE-hard already for a fixed specification and for a fixed template, and it can be solved in exponential time for specifications of infinite executions given by nondeterministic Büchi automata or LTL formulas (§1, p. 27:2; Theorems 3.7 and 3.9, p. 27:13; Theorem 4.5, p. 27:24).

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §4, Corollary 4.7, p. 27:24, with Theorem 4.6 on the same page and Theorem 3.11, pp. 27:17–27:18.
