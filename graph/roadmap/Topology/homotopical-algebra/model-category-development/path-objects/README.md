# Path objects

In a category with specified weak equivalences, a path object for $A$ consists of an object $P$, maps $p_0,p_1:P\to A$ and a weak equivalence $s:A\to P$ with $p_0\circ s=p_1\circ s=\mathrm{id}_A$. No fibration condition on the endpoint maps is imposed here.

## Idea

Think of paths in a space. The two maps evaluate a path at its endpoints, and the section sends a point to its constant path. Evaluating a constant path at either end gives back that point.

## Statements

- [Two endpoint evaluations and constant paths (`HomotopicalAlgebra.PathObject`)](two-endpoint-evaluations-and-constant-paths.md)
