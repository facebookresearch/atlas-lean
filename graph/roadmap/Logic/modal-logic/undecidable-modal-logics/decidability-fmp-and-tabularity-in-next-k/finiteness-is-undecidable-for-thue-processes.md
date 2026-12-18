# Finiteness is undecidable for Thue processes over two letters

No algorithm decides, given a Thue process $\mathfrak T$ over the two-letter alphabet $A = \{w, b\}$, whether the monoid presented by $\mathfrak T$ is finite: the set of codes of these Thue processes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here a Thue process over $A$ is a finite set of equations $u \approx v$ with $u, v \in A^*$, the words over $A$ with the empty word included, and the monoid it presents is the quotient of $A^*$ by the least congruence containing its equations ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)). The page assumes that Thue processes over $A$ are coded by natural numbers through a coding computable in both directions: the code of a Thue process is computable from it, and from a number one can compute whether it is a code and, if it is, the Thue process it codes.

## Remarks

The source's claims beyond the statement above. Kracht and Wolter derive item 5 of Theorem 55 from item 4. Given a procedure that decides finiteness, they decide whether $\mathfrak T$ presents the semigroup with one element by first asking whether the presented semigroup is infinite, in which case it has more than one element. Otherwise $\mathfrak T$ is decidable, since the equations derivable from $\mathfrak T$ are recursively enumerable, and so is their complement, an equation failing in $\mathfrak T$ exactly when some finite semigroup satisfying every equation of $\mathfrak T$ refutes it (§12, Theorem 55, p. 40). The page adds the reading of the semigroup the source attaches to $\mathfrak T$ as the monoid presented by $\mathfrak T$, and the assumption on the coding.

## Depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality is undecidable for Thue processes over two letters](triviality-is-undecidable-for-thue-processes.md)
- [A Thue process that presents a finite monoid has a decidable word problem](finite-monoid-thue-process-has-decidable-word-problem.md)
- [Decidability transfers down Turing reducibility](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/of-turing-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 55(5) and its argument, p. 40.
