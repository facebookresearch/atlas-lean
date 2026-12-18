# Satisfiability of arbitrary arrow update logic is undecidable

Let $A$ be a finite set of at least six agents and $P = \{p_0, p_1, \dots\}$ a countably infinite set of propositional variables, and encode the formulas of [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) AAUL over $P$ and $A$ as natural numbers by a primitive recursive encoding with primitive recursive decoding. Then the set of satisfiable formulas of AAUL, those true at some state of some model, is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md): no multi-stack machine decides, given the code of a formula, whether the formula is satisfiable.

The page assumes the encoding of formulas.

## Remarks

The source's claims beyond the statement above. The source states the undecidability in its abstract, as a consequence of the co-r.e.-hardness that it obtains by a reduction from the tiling problem (accepted manuscript p. 1), and again in its conclusion, where it notes that the same holds for related logics, among them APAL, GAL and CAL (Section 4, accepted manuscript p. 19). It cites the undecidability of the tiling problem from its reference [5], R. Berger, *The undecidability of the domino problem*, Memoirs of the American Mathematical Society 66, 1966 (Section 3.1, accepted manuscript p. 6). Its propositional variables form a countable set $P$ and its agents a finite set $A$ with at least six elements (Section 2, accepted manuscript p. 4), and fixes no encoding of formulas; the page adds the encoding and that $P$ is infinite.

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem reduces to satisfiability of arbitrary arrow update logic](tiling-reduces-to-satisfiability.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [North and east matches suffice](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/is-valid-iff.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: abstract, p. 1; Section 2, p. 4; Section 3.1, p. 6; Section 3.2, Theorem 1 and its proof, pp. 18–19; Section 4, p. 19.
