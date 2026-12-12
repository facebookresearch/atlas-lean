# Timed regularity of the shuffle of two timed regular languages is undecidable

No algorithm decides whether the shuffle of the timed languages of two given timed automata is again timed regular.

**Theorem.** It is undecidable, given two [timed automata](timed-automata-over-finite-timed-words.md) over finite timed words, whether the [shuffle](shuffle-of-timed-languages.md) of their languages is timed regular.

## Depends on

- [The shuffle of timed languages](shuffle-of-timed-languages.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- The undecidability of universality for timed automata over finite timed words with positive delays (Adams, Ouaknine and Worrell, *Formal Modeling and Analysis of Timed Systems (FORMATS 2007)*, Lecture Notes in Computer Science 4763, pp. 25–37, Theorem 2), which the reduction starts from.
- [Timed regular languages are not closed under shuffle](timed-regular-languages-are-not-closed-under-shuffle.md)

## Expansion

The source's published reduction does not establish this theorem: it fails in both of its cases. In the case where the given language is universal, the proof asserts that the shuffle is then the set of all timed words over the extended alphabet, which is false, since every word of the shuffle contains the two occurrences of the second witness's letter. In the other case, where the given language is not universal, the proof asserts that a word lies in a certain intersection exactly when its suffix lies in a non-regular language; that equivalence fails when the given language's alphabet contains the letter the second witness uses, because the shuffle may take that letter from the prefix instead, and there are then non-universal languages whose shuffle is timed regular.

So this page's statement needs either a page giving a corrected reduction — one route is to keep the alphabets of the two witnesses disjoint from the given language's — or another source that settles it.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 5 with its proof, and the paragraph on Problems 1 to 3 after it.
