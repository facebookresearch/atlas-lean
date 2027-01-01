# The three-variable guarded fragment with one functional relation is undecidable

Already with three variables, the guarded fragment becomes undecidable when one binary relation is required to be functional.

**Theorem (Grädel).** Satisfiability for the three-variable [guarded fragment](guarded-fragment.md) $\mathrm{GF}^3$ extended by one functional relation, a distinguished binary relation symbol that must denote a partial function, is undecidable, and so is its finite satisfiability.

By contrast, the two-variable guarded fragment extended by number restrictions, which generalize functionality, remains decidable (Kazakov gives a polynomial translation of it into $\mathrm{GF}$).

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Three guarded variables and one functional relation characterize grids](three-guarded-variables-characterize-grids.md)
- [Guarded tile constraints for a sentence characterizing grids](guarded-tile-constraints-for-grids.md)
- [A domino criterion for conservative reduction classes](domino-criterion-for-conservative-reductions.md)
- [Periodic tiling and failure to tile are recursively inseparable](periodic-tiling-and-failure-to-tile-are-inseparable.md)

## Expansion

What remains is an effective coding of the sentences of this fragment and a closure result for adjoining the guarded tile constraints with fresh unary symbols, keeping three variable names and the single functionality requirement.

## Remarks

The source's claims beyond the statement above. Grädel proves that even $\mathrm{GF}^3$ without equality together with one functionality statement is a [conservative reduction class](domino-criterion-for-conservative-reductions.md) (Theorem 5.8 of the author's copy). For the extension by transitivity, see [the two-variable guarded fragment with two transitive relations](gf2-with-two-transitive-relations-is.md).

## Sources

- E. Grädel, "On the restraining power of guards", *Journal of Symbolic Logic* 64(4):1719–1742, 1999, doi:10.2307/2586808; read in the author's copy at <https://logic.rwth-aachen.de/pub/graedel/Gr-jsl99.ps>, whose numbering is used here: Section 5.1 (Theorem 5.6, Lemma 5.7) and Theorem 5.8.
- Y. Kazakov, "A polynomial translation from the two-variable guarded fragment with number restrictions to the guarded fragment", in *Logics in Artificial Intelligence (JELIA 2004)*, Lecture Notes in Computer Science 3229, Springer, 2004, pp. 372–384, doi:10.1007/978-3-540-30227-8_32; read in the author's open-access copy at <http://www.cs.ox.ac.uk/people/yevgeny.kazakov/publications/confs/Kaz04GF2N.pdf>: Section 1, which states the undecidability.
- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl, 2021, paper 36, <https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36>; read as arXiv:2106.15250v2, <https://arxiv.org/abs/2106.15250v2>: the paragraph before Theorem 9, which states that finite satisfiability of this fragment is undecidable, citing Grädel.
