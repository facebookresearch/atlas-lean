# Relabeling respects composition and homogeneous changes of basis

**Lemma (derived from the homogeneous matrix rule of Gasharov–Peeva–Welker, Construction 3.2, pp. 525–526; the composition identity is not stated there).** Let $I\subset S$ and $I'\subset S'$ be proper monomial ideals in finely graded polynomial rings over a common field $k$. Suppose $\varphi:L_I\to L_{I'}$ between their lcm-lattices preserves finite joins, including the empty join, and is a bijection on atoms. For composable degree-zero maps $A:F\to G$ and $B:G\to H$ of multigraded free $S$-modules, choose homogeneous bases with degrees in $L_I$, using the same intermediate basis for both maps. Then

$$
\varphi(B\circ A)=\varphi(B)\circ\varphi(A).
$$

In the matrix product, a nonzero contribution through an intermediate degree $\ell$ from a source degree $m$ to a target degree $q$ has $q\mid\ell\mid m$. Its monomial factors multiply to $(m/\ell)(\ell/q)=m/q$. After relabeling they multiply to $\varphi(m)/\varphi(q)$, with the same product of scalars. All contributions to a given entry therefore add with the same scalars before and after relabeling, including when their sum is zero.

The rule preserves identity and zero maps. Consequently a homogeneous change of basis, viewed as a degree-zero isomorphism between the two based versions of a module, relabels to an isomorphism with the relabeled inverse. The relabeled matrix in the new bases is thus related to the old one by the corresponding relabeled basis changes. In particular, consecutive relabeled differentials compose to zero, and homogeneous basis changes give isomorphic relabeled multigraded complexes.

## Depends on

- [Relabeling a degree-zero map along an lcm-lattice map](relabeling-a-degree-zero-map.md), for the entrywise rule and the termwise construction on complexes.

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, Construction 3.2, pp. 525–526 (the homogeneous matrix rule and the assertion of invariance under homogeneous changes of basis).
