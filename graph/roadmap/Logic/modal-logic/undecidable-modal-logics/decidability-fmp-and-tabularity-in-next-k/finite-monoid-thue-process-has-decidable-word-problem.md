# A Thue process that presents a finite monoid has a decidable word problem

There is an algorithm that, given a Thue process $\mathfrak T$ over $A = \{w, b\}$ such that the monoid presented by $\mathfrak T$ is finite, and given words $u, v \in A^*$, decides whether $u = v$ in that monoid. In particular, every Thue process over $A$ that presents a finite monoid has a decidable word problem.

Here a Thue process over $A$ is a finite set of equations $u \approx v$ with $u, v \in A^*$, the words over $A$ with the empty word included, and the monoid it presents is the quotient of $A^*$ by the least congruence containing its equations ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)). Decidability is by [multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The page assumes that words over $A$ and Thue processes over $A$ are coded by natural numbers through codings computable in both directions: the code of an object is computable from the object, and from a number one can compute whether it is a code and, if it is, the object it codes.

## Remarks

The source states, in the argument for item 5 of Theorem 55: "With $\mathfrak T$ given, decide whether it presents an infinite semigroup. If yes, then that semigroup is not the one–element semigroup. If not, $\mathfrak T$ is decidable. For the set of equations derivable from $\mathfrak T$ is recursively enumerable. Its complement is now also recursively enumerable, since an equation fails in $\mathfrak T$ iff it fails in a finite semigroup validating all equations of $\mathfrak T$." (Kracht and Wolter, p. 40).

The page adds the uniform form of the procedure, which the source's argument gives, the reading of "the semigroup presented by $\mathfrak T$" as the monoid presented by $\mathfrak T$, and the assumptions on the codings.

## Depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, the argument for Theorem 55(5), p. 40.
