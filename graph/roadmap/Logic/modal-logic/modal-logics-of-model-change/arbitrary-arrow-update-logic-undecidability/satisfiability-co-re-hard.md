# Satisfiability of arbitrary arrow update logic is co-r.e.-hard

Let $A$ be a finite set of at least six agents and $P = \{p_0, p_1, \dots\}$ a countably infinite set of propositional variables, and encode the formulas of [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) AAUL over $P$ and $A$ as natural numbers by a primitive recursive encoding with primitive recursive decoding. Then the set of satisfiable formulas of AAUL, those true at some state of some model, is co-r.e.-hard: for every predicate $X$ on $\mathbb N$ that is [co-recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), there is a computable function $f$ from $\mathbb N$ to the formulas of AAUL such that, for every $n \in \mathbb N$, $X(n)$ holds if and only if $f(n)$ is satisfiable.

The page assumes the encoding of formulas, and reads co-r.e.-hardness as hardness under many-one reductions.

## Remarks

The source states: "**Theorem 1.** The satisfiability problem of AAUL is co-RE hard." (Section 3.2, accepted manuscript p. 18), and proves it so: "The tiling problem is known to be co-RE complete [5], therefore the satisfiability problem of AAUL is co-RE hard." (accepted manuscript p. 19), where [5] is R. Berger, "The undecidability of the domino problem", *Memoirs of the American Mathematical Society* 66, 1966. It fixes the setting with "Let $P$ be a countable set of propositional variables and $A$ a finite set of agents. We assume that $|A| \ge 6$." (Section 2, accepted manuscript p. 4), and fixes no encoding of formulas or kind of reduction; the page adds the encoding, that $P$ is infinite and the reading of co-r.e.-hardness.

The source's claims beyond the statement above. "Whether AAUL’s satisfiability problem is co-RE is not currently known." (Section 3.1, accepted manuscript p. 6). "It is not currently known whether the satisfiability problems of AAUL, APAL and GAL are co-RE." (Section 4, accepted manuscript p. 19).

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The tiling problem reduces to satisfiability of arbitrary arrow update logic](tiling-reduces-to-satisfiability.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, p. 4; Section 3.1, p. 6; Section 3.2, Theorem 1 and its proof, pp. 18–19; Section 4, p. 19.
