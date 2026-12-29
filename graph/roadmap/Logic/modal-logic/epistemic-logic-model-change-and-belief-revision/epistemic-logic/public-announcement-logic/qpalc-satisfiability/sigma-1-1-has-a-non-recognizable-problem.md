# Some problem in Σ¹₁ is not recognizable by a multi-stack machine

Some predicate on $\mathbb{N}$ in the [analytical class $\Sigma^1_1$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) is not [recognizable](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) by a multi-stack machine. A predicate is [recognizable by a multi-stack machine exactly when it is recursively enumerable](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md), so $\Sigma^1_1$ contains a problem that is not recursively enumerable. The complement of the [halting set](../../../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md), the set of $n \in \mathbb{N}$ such that the partial recursive function with code number $n$ does not halt on input $0$, is such a predicate.

## Depends on

- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [The arithmetical class $\Pi_n$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [A predicate is recognizable iff it many-one reduces to the halting set](../../../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md)
- [The complement of the halting set is not many-one reducible to it](../../../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/not-many-one-reducible-not-halting.md)

## Expansion

A good expansion states on pages of their own that every arithmetical predicate is in $\Sigma^1_1$ and that the complement of the halting set is in $\Pi_1$ but not recursively enumerable, or cites a source that settles the statement.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, Definition 6 (not read; unverified), for the class $\Sigma^1_1$ as the linked page defines it. The statement is derived here.
