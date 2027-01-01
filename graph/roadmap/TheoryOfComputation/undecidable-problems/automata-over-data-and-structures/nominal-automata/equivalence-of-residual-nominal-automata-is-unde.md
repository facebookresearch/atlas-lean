# Equivalence of residual nominal automata is undecidable

No algorithm decides whether two given residual nominal automata accept the same language.

**Proposition.** Equivalence of [residual nominal automata](nominal-automata-and-residual-nominal-automata.md) is undecidable:
given residual nominal automata $\mathcal{A}_1, \mathcal{A}_2$, it is undecidable whether $\mathcal{L}(\mathcal{A}_1) = \mathcal{L}(\mathcal{A}_2)$.
The result also holds within the class of non-guessing automata. The proof (Proposition 5.3 of the source) reduces universality of nondeterministic nominal automata, not of residual ones, which is decidable: from $\mathcal{A}$ it builds two residual automata that are equivalent exactly when $\mathcal{L}(\mathcal{A}) = \Sigma^*$.

This contrasts with universality, which is decidable for residual nominal automata; equivalence of nondeterministic nominal
automata is undecidable as well, and the result shows that residuality does not restore decidability.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of non-guessing two-support nominal automata](universality-of-non-guessing-two-support-nominal-automata.md)
- [Two residual nominal automata that are equivalent exactly when a given one is universal](residual-nominal-automata-from-a-universality-question.md)

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Proposition 5.3 with its proof, Construction 5.2, Proposition 5.1 (universality of residual automata) and the remark after Proposition 5.4 on non-guessing automata.
