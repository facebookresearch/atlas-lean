# Integer solvability of polynomial equations reduces to ALCISCC++ concept satisfiability

There is an algorithm that constructs, from a polynomial $f \in \mathbb Z[x_1, \dots, x_n]$ with $n \ge 1$, a concept $E_f$ of $\mathcal{ALCISCC}^{++}$ over a finite signature such that

$$
f \text{ has a zero in } \mathbb Z^n \iff E_f^{\mathcal I} \ne \emptyset \text{ for some finite interpretation } \mathcal I .
$$

The concept $E_f$ is a conjunction of constraint expressions $\mathrm{sat}(\mathit{con})$ in which every $\mathit{con}$ is a single set or cardinality constraint, also in the nested ones, and it uses inverse roles. No terminology is given besides the concept.

So [Hilbert's tenth problem over $\mathbb Z$](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) reduces to concept satisfiability in $\mathcal{ALCISCC}^{++}$.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Satisfiable](satisfiable.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)

## Proof depends on

- [Integer zeros of a polynomial as solutions of a system of products in positive integers](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/integer-zeros-as-products-of-positive-integers.md)
- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)
- [Inverse-role multiplication constraints force the product cardinality](alciscc-product-constraints-cardinality.md)
- [Realizing the inverse-role product constraints for given concept extensions](realizing-the-product-constraints.md)
- [Concept inclusions as constraint expressions in ALCSCC++](concept-inclusions-as-constraint-expressions.md)

## Expansion

A good expansion first compares the statement with the reduction announced before Theorem 9 in the paper of Baader, Bednarczyk and Rudolph, then gives the construction of $E_f$, the integer zero obtained from an interpretation, and the interpretation obtained from an integer zero as separate steps.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, the paragraph before Theorem 9, p. 620 (not read; unverified), for the statement of the reduction.

The construction and its proof are derived here.
