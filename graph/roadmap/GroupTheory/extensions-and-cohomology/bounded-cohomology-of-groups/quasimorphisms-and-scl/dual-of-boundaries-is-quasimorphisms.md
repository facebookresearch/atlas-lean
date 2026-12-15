# Dual of boundaries and quasimorphisms

Let $G$ be a [group](../../../group-basics/group.md). Write $\widehat Q(G)$ for the vector space of real-valued [quasimorphisms](quasimorphism-and-defect.md) on $G$, and $H^1(G;\mathbb{R})$ for the first real cohomology of $G$. The [dual space](../../../../Topology/topological-modules/dual-space.md) of $B_1(G;\mathbb{R})$ with the [Gersten boundary norm](gersten-boundary-norm.md), the space of its [bounded linear](../../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md) functionals, is identified by restriction with

$$
\widehat Q(G)/H^1(G;\mathbb{R}).
$$

For a representative $\phi \in \widehat Q(G)$, the [operator norm](../../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md) of the corresponding functional is its [defect](quasimorphism-and-defect.md):

$$
\|\phi|_{B_1(G;\mathbb{R})}\|_{\mathrm{op}}
= D(\phi) = \|\delta\phi\|_\infty,
$$

where $\delta\phi$ is the coboundary of $\phi$.

## Depends on

- [Quasimorphism and defect](quasimorphism-and-defect.md)
- [Gersten boundary norm](gersten-boundary-norm.md)
- [Group](../../../group-basics/group.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Expansion

- Define the first real cohomology $H^1(G;\mathbb R)$ of $G$, the [homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md) $G \to \mathbb R$, and the coboundary $\delta\phi(g,h) = \phi(g) + \phi(h) - \phi(gh)$ of a function $\phi \colon G \to \mathbb R$ (Calegari, Section 2.4).
- Define a vector space over $\mathbb R$: a set with an addition making it an abelian group and a scalar multiplication by real numbers satisfying the distributive, associative and unit laws.

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.56, p. 30.
