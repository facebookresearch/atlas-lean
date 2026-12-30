# Every relative singular homology class in $H_n(X, A; G)$ is the image $f_*(\alpha)$ of a class $\alpha \in H_n(K, L; G)$ of a finite $\Delta$-complex pair $(K, L)$ under a map of pairs $f\colon (K, L) \to (X, A)$

Let $X$ be a topological space, $A \subseteq X$ a subspace, $G$ an abelian group and $n \ge 0$. For every class $c \in H_n(X, A; G)$ in relative singular homology with coefficients in $G$, there exist a finite $\Delta$-complex $K$, a subcomplex $L \subseteq K$, a continuous map $f\colon K \to X$ with $f(L) \subseteq A$, and a class $\alpha \in H_n(K, L; G)$ such that the induced homomorphism $f_*\colon H_n(K, L; G) \to H_n(X, A; G)$ sends $\alpha$ to $c$.

## Proof sketch

Represent $c$ by a relative cycle $z = \sum_i g_i\sigma_i$ with $\partial z \in C_{n-1}(A; G)$. Take one $n$-simplex $\Delta_i$ for each $\sigma_i$. Glue two $(n-1)$-faces by the order-preserving linear homeomorphism exactly when the corresponding $\sigma_i$ restrict to the same singular simplex on them. This gives a finite $\Delta$-complex $K$. By the universal property of the quotient topology, the $\sigma_i$ induce a map $f\colon K \to X$. Let $L$ be the union of the closed $(n-1)$-simplices of $K$ that $f$ maps into $A$. With $\tau_i$ the characteristic maps, $\partial\big(\sum g_i\tau_i\big)$ has the same coefficients as $\partial z$, so it lies in $C_{n-1}(L; G)$. Its class $\alpha$ satisfies $f_*(\alpha) = c$, since $f \circ \tau_i = \sigma_i$.

## Expansion

- A $\Delta$-complex structure on a topological space.
- A subcomplex of a $\Delta$-complex and the associated pair $(K,L)$.

## Depends on

- [Relative singular homology with coefficients](relative-homology-with-coefficients.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)

## Proof depends on

- [Continuity out of a disjoint union](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuity-out-of-a-disjoint-union.md), for the map on the simplex copies.
- [Quotient projection for a relation](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/quotient-projection-for-a-relation.md), for the face identifications.
- [Factoring continuous maps through a quotient map](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-factorisation.md), for the map $f:K\to X$.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
