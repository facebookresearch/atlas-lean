# Unrestricted DRA membership is undecidable for one-register inputs

Given a nondeterministic register automaton $A$ with one register, no guessing and no $\varepsilon$-transitions, it is undecidable whether there is a deterministic register automaton $B$ with $L(B)=L(A)$. These are languages of finite data words over equality atoms. There is no prescribed bound on the number of registers of $B$.

## Depends on

- [Register automata on data words and the DRA membership problem](register-automata-on-data-words.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness from zero is undecidable for four lossy counters](four-counter-finiteness-is-undecidable.md)
- [One register recognizes the complement of the run encodings](one-register-recognition-of-bad-run-encodings.md)
- [Finiteness of the counter machine characterizes determinisability](lossy-counter-finiteness-and-dra-membership.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §§1.2–1.3, Theorem 1.4, p. 9:4, and [§8.2.1, Corollary 8.3](https://arxiv.org/pdf/2104.03690v4#page=30), p. 9:30.
