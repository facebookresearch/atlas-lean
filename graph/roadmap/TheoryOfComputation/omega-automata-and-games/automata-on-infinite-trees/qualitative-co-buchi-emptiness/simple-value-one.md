# The value-1 problem for simple word automata is undecidable

Given a simple probabilistic word automaton $A$ over a finite alphabet $\Sigma$ and a set $F$ of its states, let $P_A(u)$ be the probability of ending in $F$ after reading the finite word $u$ from the initial state. There is no algorithm deciding whether $\sup_{u\in\Sigma^*} P_A(u)=1$. The question does not ask for a word of probability exactly one: the question is whether for every $\varepsilon>0$ there exists a finite word $u$ with $P_A(u)\geq 1-\varepsilon$.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From a strict cut-point to value 1 for simple automata](finite-word-reduction.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.3, Theorem 2.5 (attributed to Gimbert and Oualhadj).
- H. Gimbert and Y. Oualhadj, “Probabilistic Automata on Finite Words: Decidable and Undecidable Problems”, ICALP 2010, pp. 527–538; [author version](https://hal.science/hal-00456538v2), Definitions 1–2 and Theorem 4.
