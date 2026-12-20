# Inverse-role multiplication constraints force the product cardinality

Let $A, B, C$ be concept names and let $r, s$ be auxiliary role names in
$\mathcal{ALCISCC}^{++}$ with inverse roles enabled. In every finite
interpretation $\mathcal I$ satisfying the
[inverse-role multiplication constraints](alciscc-cardinality-product-constraints.md)
for $A, B, C, r, s$,

$$
|C^{\mathcal I}| = |A^{\mathcal I}| \cdot |B^{\mathcal I}|.
$$

## Depends on

- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)
- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)

## Proof depends on

- [Inverse-role constraints force a Cartesian-product role extension](alciscc-product-role-equals-cartesian-product.md)
- [Cardinality of the Cartesian product of two finite sets](../../../../SetTheory/finite-sets/cartesian-products-of-finite-families/card-product.md)
- [Counting a finite set by its fibers](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/card-eq-sum-card-fiberwise.md)
- [Bijections between finite sets preserve cardinality](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-nbij.md)

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616-623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Example 8, p. 620 (the product cardinality identity and the conditions on $r$ and $s$); §2, Definition 1, p. 617 (finite interpretations and local versus global substitution).
