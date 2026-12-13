# Finiteness is undecidable for Thue processes over two letters

No algorithm decides, given a Thue process $\mathfrak T$ over the two-letter alphabet $A = \{w, b\}$, whether the monoid presented by $\mathfrak T$ is finite: the set of codes of these Thue processes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here a Thue process over $A$ is a finite set of equations $u \approx v$ with $u, v \in A^*$, the words over $A$ with the empty word included, and the monoid it presents is the quotient of $A^*$ by the least congruence containing its equations ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)). The page assumes that Thue processes over $A$ are coded by natural numbers through a coding computable in both directions: the code of a Thue process is computable from it, and from a number one can compute whether it is a code and, if it is, the Thue process it codes.

## Remarks

The source states: "5. It is undecidable whether a Thue–process over $A$ presents a finite semigroup." (Kracht and Wolter, Theorem 55, p. 40), where "Let $A$ be a two–letter alphabet." (p. 40). Its argument reads: "The fifth can be seen as follows. Suppose we can decide whether $\mathfrak T$ presents a finite semigroup. Then we can decide whether $\mathfrak T$ presents the one–element semigroup in the following way. With $\mathfrak T$ given, decide whether it presents an infinite semigroup. If yes, then that semigroup is not the one–element semigroup. If not, $\mathfrak T$ is decidable. For the set of equations derivable from $\mathfrak T$ is recursively enumerable. Its complement is now also recursively enumerable, since an equation fails in $\mathfrak T$ iff it fails in a finite semigroup validating all equations of $\mathfrak T$." (p. 40).

The page adds the reading of "the semigroup presented by $\mathfrak T$" as the monoid presented by $\mathfrak T$, and the assumption on the coding.

## Depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality is undecidable for Thue processes over two letters](triviality-is-undecidable-for-thue-processes.md)
- [A Thue process that presents a finite monoid has a decidable word problem](finite-monoid-thue-process-has-decidable-word-problem.md)
- [Decidability transfers down Turing reducibility](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/of-turing-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 55(5) and its argument, p. 40.
