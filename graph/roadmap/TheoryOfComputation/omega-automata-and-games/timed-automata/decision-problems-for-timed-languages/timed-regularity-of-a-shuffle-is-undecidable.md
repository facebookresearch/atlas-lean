# Timed regularity of the shuffle of two timed regular languages is undecidable

No algorithm decides whether the shuffle of the timed languages of two given timed automata is again timed regular.

**Theorem.** It is undecidable, given two [timed automata](timed-automata-over-finite-timed-words.md) over finite timed words, whether the [shuffle](shuffle-of-timed-languages.md) of their languages is timed regular.

## Depends on

- [The shuffle of timed languages](shuffle-of-timed-languages.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- The undecidability of universality for timed automata over finite timed words, which the reduction starts from. This folder has no page for it on `main`; one is added by the pull request that expands the determinizability node, and this page should link it once that lands.
- [Timed regular languages are not closed under shuffle](timed-regular-languages-are-not-closed-under-shuffle.md)

## Expansion

The source's proof builds, from a timed automaton for $L$ and a fresh letter $c$, a language whose shuffle with the witness $R_2$ is timed regular when $L$ is universal and not timed regular otherwise, so universality reduces to the question. Its first case is argued by the claim that the shuffle is then the set of all timed words over the extended alphabet; that claim is false, since every word of the shuffle contains the two occurrences of $b$ that $R_2$ contributes, though the shuffle is timed regular in that case for a different reason. A page for the reduction should state the first case correctly.

The source also draws three bounded-resource variants from the same proof, on whether the shuffle is accepted by a timed automaton with given resources, with fewer clocks, or by a deterministic one. Its argument for them rests on that same false claim, by way of a clockless witness, so none of them is stated here; a corrected argument would settle them.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 5 with its proof, and the paragraph on Problems 1 to 3 after it.
