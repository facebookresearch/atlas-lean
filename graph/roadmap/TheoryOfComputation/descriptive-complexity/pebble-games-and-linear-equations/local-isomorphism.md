# Local isomorphisms of pebbled positions

Let $A,B$ be finite structures on nonempty universes in the same finite, purely relational signature. A relation symbol $R$ of arity $r\ge1$ is interpreted by subsets $R^A\subseteq A^r$ and $R^B\subseteq B^r$. A position is a set $p\subseteq A\times B$ of paired elements. It is a **local isomorphism** if it is the graph of a bijection $h$ from a subset of $A$ to a subset of $B$ and, for every $R$ and every tuple from its domain,

$$
(a_1,\ldots,a_r)\in R^A\quad\Longleftrightarrow\quad(h(a_1),\ldots,h(a_r))\in R^B.
$$

For finite simple graphs the relation to check is adjacency: both edges and nonedges must agree. When several pebbles occupy the same vertex, their partners must agree there too, in both directions.

## Depends on

- [Finite relational structures](../../np-completeness/satisfiability/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §2, pp. 4–5.
- L. Libkin, *Elements of Finite Model Theory* (Springer, 2004), [author’s copy](https://www.cs.toronto.edu/~libkin/fmt/fmt.pdf), §§2.1, 3.2.
