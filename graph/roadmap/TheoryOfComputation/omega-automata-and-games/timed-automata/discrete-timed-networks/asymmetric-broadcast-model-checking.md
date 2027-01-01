# Parameterized model checking of asymmetric-broadcast systems

**Theorem (as stated by Aminof, Rubin, Spegni and Zuleger, who credit it to Esparza, Finkel and Mayr).** The [parameterized model-checking problem](parameterized-model-checking-problem.md) for [RBA-systems](controllers-and-asymmetric-broadcast.md), with an RBA-template $P$ in place of an RB-template, is undecidable for specifications of infinite executions given by nondeterministic [Büchi automata](../../emptiness-of-b-chi-automata/mem-language-iff.md), which define the ω-regular sets, or by [LTL formulas](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md), and decidable for specifications of finite executions given by [nondeterministic finite automata](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md), which define the regular sets. Undecidable means that no multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) it.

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

None.

## Expansion

The source cites both facts from Esparza, Finkel and Mayr, *On the verification of broadcast protocols*, Proceedings of the 14th Symposium on Logic in Computer Science (LICS 1999), pp. 352–359, its reference [EFM99] (not read; unverified), and gives no proof. A good expansion reads that paper and links pages for the two results the source takes from it, in that paper's own model, and for their translation to the sets of executions of RBA-systems used here. The graph already states, for broadcast protocols, that [repeated coverability is undecidable](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/broadcast-networks/repeated-coverability-for-unrestricted-protocols.md), also credited to Esparza, Finkel and Mayr.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §3.5, p. 27:17 (the sentence before Theorem 3.11, crediting both facts to [EFM99]) and §1, pp. 27:2–27:3 (the undecidability for liveness specifications, credited to [EFM99], with liveness specifications given by LTL formulas or nondeterministic Büchi automata, p. 27:2).
