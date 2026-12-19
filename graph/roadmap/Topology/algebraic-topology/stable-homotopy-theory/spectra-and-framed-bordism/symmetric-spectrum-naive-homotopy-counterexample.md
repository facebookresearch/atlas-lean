# A symmetric stable equivalence that changes naive homotopy groups

**Lemma (Hovey–Shipley–Smith, Example 3.1.10).** For symmetric spectra of pointed simplicial sets, let $F_n$ be the left adjoint to evaluation at level $n$, with evaluation valued in pointed simplicial sets. Let $S^0$ and $S^1$ denote the pointed simplicial zero-sphere and circle. The map $\lambda:F_1S^1\to F_0S^0$ adjoint to the identity of level one of the sphere spectrum $F_0S^0$ is a stable equivalence. It does not induce an isomorphism on naive degree-zero homotopy groups.

For a symmetric spectrum $X$, write $X_m$ for its level-$m$ pointed simplicial set and $\pi_m(X_m)$ for the $m$-th homotopy group of its geometric realization at the basepoint. The naive degree-zero group is the colimit of these groups over sufficiently large levels $m$, with transition maps given by suspension followed by the structure maps. Example 3.1.10 computes this group as a countably infinite direct sum of copies of $\mathbb Z$ for $F_1S^1$ and as $\mathbb Z$ for $F_0S^0$.

For a pointed simplicial set $K$, let $\Omega K=\operatorname{Map}_*(S^1,K)$ be the pointed simplicial mapping space from the circle to $K$. Let $E$ be an injective symmetric $\Omega$-spectrum, so it has the extension property against monomorphisms that are level equivalences, and its adjoint structure maps are weak equivalences. Applying the simplicial mapping space of symmetric spectra into $E$ to $\lambda$ gives the adjoint structure map $E_0\to\Omega E_1$. This map is a weak equivalence by the $\Omega$-spectrum condition, so Proposition 3.1.4 gives the asserted stable equivalence. Thus forgetting the symmetric actions need not preserve stable equivalences.

## Depends on

- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [The smash product of pointed simplicial sets](../smash-product-of-pointed-simplicial-sets.md)

## Sources

- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, Definition 3.1.1, Proposition 3.1.4, Definition 3.1.9 and Example 3.1.10.
