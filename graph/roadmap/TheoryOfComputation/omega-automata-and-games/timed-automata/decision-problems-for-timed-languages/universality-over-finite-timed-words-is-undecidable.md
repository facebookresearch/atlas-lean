# Universality of timed automata over finite timed words is undecidable

No algorithm decides whether a timed automaton accepts every finite timed word over its alphabet.

**Theorem.** One cannot decide, for a given [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$ with input alphabet $\Sigma$, whether $L(\mathcal{A}) = (\mathbb{R} \times \Sigma)^\star$.

This is the finite-word form of the problem; for timed Büchi automata on infinite timed words [universality is Π¹₁-hard](../universality-of-timed-automata-is-undecidable.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); that paper was not read here, and the statement is quoted from the citation of it in O. Finkel, "Undecidable problems about timed automata", FORMATS 2006, Lecture Notes in Computer Science 4202, pp. 187–199, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14), read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), in the proof of its Theorem 1.
