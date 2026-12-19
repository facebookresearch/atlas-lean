# Relative Hurewicz map

Let $n \ge 1$, let $(X, A)$ be a pair of spaces, and let $x_0 \in A$. Relative singular homology has integer coefficients. Fix a generator $\beta$ of the infinite cyclic group $H_n(D^n, S^{n-1})$ and a basepoint $s_0 \in S^{n-1}$. Represent elements of the relative homotopy group (for $n = 1$, the pointed set) $\pi_n(X, A, x_0)$ as homotopy classes of maps of triples $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$. The *relative Hurewicz map* $h\colon \pi_n(X, A, x_0) \to H_n(X, A)$ is $h([f]) = f_*(\beta)$. Here $f_*\colon H_n(D^n, S^{n-1}) \to H_n(X, A)$ is the induced map on relative singular homology, and its value depends only on the homotopy class of $f$.

## Depends on

- [Relative singular homology of a pair of spaces](../singular-homology/relative-homology.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Relative singular homology of the pair $(D^n, S^{n-1})$: $H_k(D^n, S^{n-1}) \cong \mathbb{Z}$ for $k = n$ and $0$ for $k \ne n$](../singular-homology/disk-sphere-pair-homology.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../singular-homology/relative-homology-induced-homomorphism.md)
- [Homotopy invariance of relative singular homology with coefficients in an abelian group $G$: maps of pairs $(X, A) \to (Y, B)$ homotopic through maps of pairs induce the same homomorphisms $H_n(X, A; G) \to H_n(Y, B; G)$](../singular-homology/relative-homology-coefficients-homotopy-invariance.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 4.2, p. 369.
