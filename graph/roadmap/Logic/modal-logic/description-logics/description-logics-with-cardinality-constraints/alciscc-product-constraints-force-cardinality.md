# The inverse-role constraints force a product of cardinalities

In every finite interpretation $\mathcal I$ satisfying the
[inverse-role multiplication constraints](alciscc-cardinality-product-constraints.md)
for the concept names $A,B,C$ and auxiliary roles $r,s$,

$$
 |C^{\mathcal I}| = |A^{\mathcal I}|\cdot|B^{\mathcal I}|.
$$

## Depends on

- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)
- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)

## Proof depends on

The finite counting prerequisites are described below.

## Expansion

Example 8 first makes $r$ connect precisely each member of $A$ to every member
of $B$. It then equates the outgoing $r$- and $s$-degrees at each element and
makes the elements of $C$ exactly the targets of $s$, with at most one incoming
$s$-edge per target. To complete the dependency graph, link results counting
Cartesian products, counting a finite relation by its fibers over the first
coordinate, and preserving cardinality under a bijection (here, projection
from the $s$-edges to their targets).

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616–623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Example 8, p. 620 (product cardinality and the edge conditions); §2, Definition 1, p. 617 (finite interpretations and local versus global substitution).
