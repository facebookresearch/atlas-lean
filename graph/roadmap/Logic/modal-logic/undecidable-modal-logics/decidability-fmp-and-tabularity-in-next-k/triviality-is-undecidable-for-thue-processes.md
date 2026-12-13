# Triviality is undecidable for Thue processes over two letters

No algorithm decides, given a Thue process $\mathfrak T$ over the two-letter alphabet $A = \{w, b\}$, whether the monoid presented by $\mathfrak T$ has exactly one element: the set of codes of these Thue processes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here a Thue process over $A$ is a finite set of equations $u \approx v$ with $u, v \in A^*$, the words over $A$ with the empty word included, and the monoid it presents is the quotient of $A^*$ by the least congruence containing its equations ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)). The page assumes that Thue processes over $A$ are coded by natural numbers through a coding computable in both directions: the code of a Thue process is computable from it, and from a number one can compute whether it is a code and, if it is, the Thue process it codes.

## Remarks

The source states: "4. ([23]) It is undecidable whether a Thue–process over $A$ is trivial, that is, whether it presents the one–element semigroup." (Kracht and Wolter, Theorem 55, p. 40), where "Let $A$ be a two–letter alphabet." and the theorem is introduced by "The following is known." (p. 40). The page states item 4; item 2 is [having a decidable word problem](decidable-word-problem-is-undecidable-for-thue-processes.md) and item 5 [finiteness](finiteness-is-undecidable-for-thue-processes.md).

The page adds the reading of "the one–element semigroup" presented by a Thue process as the one-element monoid it presents, and the assumption on the coding.

## Depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source recalls item 4 among results it calls known, citing Rabin [23] without proof, and derives item 3 from it in one sentence. A good expansion links a settled proof that triviality is undecidable for finite monoid presentations over two letters. Rabin's paper concerns group presentations, and a reduction from group presentations on $n$ generators to monoid presentations gives $2n$ letters, not two; the step to two letters is what no source read here gives. Leads: M. O. Rabin, "Recursive unsolvability of group theoretic problems", *Annals of Mathematics* 67, 172–194 (1958), the source's [23], not read; monographs on string rewriting or on decision problems for semigroups; and, for groups, [triviality of finitely presented groups is undecidable](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md) and [the Adian–Rabin theorem](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/adian-rabin-theorem.md).

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 55(4), p. 40.
- M. O. Rabin, "Recursive unsolvability of group theoretic problems", *Annals of Mathematics* 67, 172–194 (1958), the source's reference [23] for item 4 (original source, cited beside the copy read; not read).
