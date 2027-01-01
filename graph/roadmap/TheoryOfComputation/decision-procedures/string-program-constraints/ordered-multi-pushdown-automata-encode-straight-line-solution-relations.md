# Ordered multi-pushdown automata encode straight-line solution relations

Let $\Psi$ be a source-normal-form straight-line formula over the ordered variables $x_1, \dots, x_n$ and finite alphabet $\Sigma$, and let $\#$ be a fresh symbol. One can effectively construct an ordered multi-pushdown automaton $A_\Psi$ over $\Sigma \cup \{\#\}$ such that

$$
L(A_\Psi) = \{w_1 \# w_2 \# \cdots \# w_n : (w_1, \dots, w_n) \in L(\Psi)\}.
$$

The construction first guesses the variables that are not outputs of relational atoms, then processes the relational atoms in reverse dependency order. Its stack gadgets copy the values needed by an input term, simulate its transducer, and retain the resulting output together with the later variables. The final phase checks all regular memberships while emitting the delimited tuple.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)
- [Rational relations and transducers](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4.1, Lemmas 8–9 (the relational-atom gadget and the OMPA encoding); full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix C.3 (formal gadget transitions).
