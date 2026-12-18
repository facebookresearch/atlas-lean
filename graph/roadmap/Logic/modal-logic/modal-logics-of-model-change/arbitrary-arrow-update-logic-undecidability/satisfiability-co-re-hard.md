# Satisfiability of arbitrary arrow update logic is co-r.e.-hard

Let $A$ be a finite set of at least six agents and $P = \{p_0, p_1, \dots\}$ a countably infinite set of propositional variables, and encode the formulas of [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) AAUL over $P$ and $A$ as natural numbers by a primitive recursive encoding with primitive recursive decoding. Then the set of satisfiable formulas of AAUL, those true at some state of some model, is co-r.e.-hard: for every predicate $X$ on $\mathbb N$ that is [co-recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md), there is a computable function $f$ from $\mathbb N$ to the formulas of AAUL such that, for every $n \in \mathbb N$, $X(n)$ holds if and only if $f(n)$ is satisfiable.

The page assumes the encoding of formulas, and reads co-r.e.-hardness as hardness under many-one reductions.

## Remarks

The source's claims beyond the statement above. The source's propositional variables form a countable set $P$ and its agents a finite set $A$ with at least six elements (Section 2, accepted manuscript p. 4), and the source fixes no encoding of formulas or kind of reduction; the page adds the encoding, that $P$ is infinite and the reading of co-r.e.-hardness. The source leaves open whether satisfiability in AAUL is co-r.e. (Section 3.1, accepted manuscript p. 6) and, in its conclusion, whether satisfiability in any of AAUL, APAL and GAL is co-r.e. (Section 4, accepted manuscript p. 19).

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The tiling problem reduces to satisfiability of arbitrary arrow update logic](tiling-reduces-to-satisfiability.md)
- [North and east matches suffice](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/is-valid-iff.md)

## Expansion

The proof of Theorem 1 (Section 3.2, accepted manuscript pp. 18–19) combines the reduction of [The tiling problem reduces to satisfiability of arbitrary arrow update logic](tiling-reduces-to-satisfiability.md) with the co-r.e.-completeness of the tiling problem, which the source credits to its reference [5], R. Berger, *The undecidability of the domino problem*, Memoirs of the American Mathematical Society 66, 1966 (accepted manuscript p. 19). No page states this co-r.e.-completeness: [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) states that the problem is undecidable and that its complement is recursively enumerable. A good expansion lists under `## Proof depends on` a page, from a source that settles it, stating that every predicate on $\mathbb N$ that is co-recognizable by a multi-stack machine many-one reduces to the set of finite sets of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) that admit a valid tiling of the plane; the folder `wang-tiles/` already has more entries than the folder limit, so such a page needs a regroup of that folder first. It also lists a page for the composition of two many-one reductions, which the same step uses. The computability of the map from instances to $\chi_{\mathit{types}}$, which the reduction page states and the source asserts at the start of the proof of Theorem 1 (accepted manuscript p. 18), could get a page of its own as well.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, p. 4; Section 3.1, p. 6; Section 3.2, Theorem 1 and its proof, pp. 18–19; Section 4, p. 19.
