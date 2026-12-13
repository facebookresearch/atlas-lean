# Timed regularity of the shuffle of two timed regular languages is undecidable

No algorithm decides whether the shuffle of the timed languages of two given timed automata is again timed regular.

**Theorem.** It is undecidable, given two [timed automata](timed-automata-over-finite-timed-words.md) over finite timed words, whether the [shuffle](shuffle-of-timed-languages.md) of their languages is timed regular.

## Depends on

- [The shuffle of timed languages](shuffle-of-timed-languages.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- The undecidability of universality for timed automata over finite timed words, whose delays are positive, which the reduction starts from. No source cited on this page settles it in that model; see the Expansion.
- [Timed regular languages are not closed under shuffle](timed-regular-languages-are-not-closed-under-shuffle.md)

## Expansion

The source's published reduction does not establish this theorem: it fails in both of its cases. In the case where the given language is universal, the proof asserts that the shuffle is then the set of all timed words over the extended alphabet, which is false, since every word of the shuffle contains the two occurrences of the second witness's letter. In the other case, where the given language is not universal, the proof asserts that a word lies in a certain intersection exactly when its suffix lies in a non-regular language; that equivalence fails when the given language's alphabet contains the letter the second witness uses, because the shuffle may take that letter from the prefix instead, and there are then non-universal languages whose shuffle is timed regular.

So this page's statement needs either a page giving a corrected reduction — one route is to keep the alphabets of the two witnesses disjoint from the given language's — or another source that settles it.

The reduction also starts from the undecidability of universality for timed automata over finite timed words with positive delays. The source states it with the citation [AD94] in Section 3 and uses it again in the proof of Theorem 5, and no source cited on this page settles it in that model. The closest cited result is by Adams, Ouaknine and Worrell. Their Theorem 2 (page 29 of the Springer pagination) concerns strictly increasing nonnegative timestamps (Section 2, page 27; Section 3, page 28); a zero first timestamp is possible, unlike here, where a finite timed word has a positive delay before every letter, the first included. The transfer of that theorem to positive delays is not settled by that paper or by the source of this page, and a page settling universality over finite timed words with positive delays would discharge this prerequisite.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 5 with its proof, and the paragraph on Problems 1 to 3 after it.
- S. Adams, J. Ouaknine and J. Worrell, "Undecidability of universality for timed automata with minimal resources", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2007)*, Lecture Notes in Computer Science 4763, pp. 25–37, Springer, 2007, doi:[10.1007/978-3-540-75454-1_4](https://doi.org/10.1007/978-3-540-75454-1_4); read in [the Springer-formatted copy on the first author's website](http://www.sara-adams.de/files/formats07.pdf), whose pagination is used here: Section 2, page 27 (timed words and Remark 2); Section 3, page 28 (universality over weakly and strongly monotonic time); Theorem 2, page 29. It is cited for what the Expansion attributes to it.
