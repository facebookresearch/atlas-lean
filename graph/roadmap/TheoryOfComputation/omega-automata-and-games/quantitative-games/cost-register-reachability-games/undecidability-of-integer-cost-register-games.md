# Undecidability of budgeted reachability in integer additive cost register games

There is no algorithm that, given a finite reachability game on an additive
cost register automaton over $\mathbb Z$ and a budget $k\in\mathbb Z$, decides
whether the system has a winning strategy from the initial state with all
registers zero. Such a strategy chooses input symbols from the history of
states and must force a visit to an accepting state with output at most $k$,
whatever transitions the environment chooses. Undecidability already holds
when the budget is fixed at $k=0$.

## Proof sketch

Alur and Raghothaman reduce the two-counter halting problem to this question:
from the program $M$ they construct its halting gadget $G_M$ and use budget
zero. A decision algorithm for these game instances would decide whether $M$
halts, since halting is equivalent to the existence of a budget-zero winning
strategy in $G_M$.

## Depends on

- [Reachability games on additive cost register automata](reachability-games-on-additive-cost-register-aut.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [From zero tests on natural counters to sign tests on integer counters](zero-tests-to-sign-tests.md)
- [A machine halts exactly when its halting gadget admits a budget-zero win](budget-zero-correctness-of-the-halting-gadget.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, LNCS 7966, pp. 37–48, §5.2, Theorem 7 and the budget-zero reduction preceding it; [full version, arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), §5.2, pp. 27–28, Definition 14 and Theorem 7. The full proof cites M. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967, for two-counter halting.
