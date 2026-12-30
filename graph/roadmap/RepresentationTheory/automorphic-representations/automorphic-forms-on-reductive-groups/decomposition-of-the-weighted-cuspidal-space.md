# Decomposition of the weighted cuspidal space with a fixed central character

Let $k$ be a number field, $M$ a connected reductive group over $k$, $Z_M$ its centre, $M(\mathbb{A})^1$ the common kernel of the maps $m \mapsto \lvert \lambda(m) \rvert$ for the rational characters $\lambda$ of $M$, and $A_{M,\infty}^+$ the group, central in $M(\mathbb{A})$, with $M(\mathbb{A}) = A_{M,\infty}^+ \times M(\mathbb{A})^1$, as on the page on [adelic points of reductive groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md). Let $\chi$ be a continuous character of $Z_M(k) \backslash Z_M(\mathbb{A})$, and let $\nu$ be the positive character of $M(\mathbb{A})$ that is trivial on $M(\mathbb{A})^1$ and agrees with $\lvert \chi \rvert$ on $Z_M(\mathbb{A})$; it exists and is unique.

Let $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ be the space of classes of measurable functions $\psi$ on $M(k) \backslash M(\mathbb{A})$ with $\psi(zm) = \chi(z) \psi(m)$ for $z \in Z_M(\mathbb{A})$, whose constant terms along all proper parabolic subgroups of $M$ over $k$ vanish almost everywhere, and with

$$
\lVert \psi \rVert^2 = \int_{Z_M(\mathbb{A}) M(k) \backslash M(\mathbb{A})} \nu^{-2} \lvert \psi \rvert^2 < \infty ,
$$

the integrand being invariant under $Z_M(\mathbb{A})$ and $M(k)$. Let $R(h)\psi(m) = \psi(mh)$ for $h \in M(\mathbb{A})$.

1. $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ is a Hilbert space, stable under every $R(h)$, and $\lVert R(h)\psi \rVert = \nu(h) \lVert \psi \rVert$ for all $\psi$. So on a nonzero space $R(h)$ has norm $\nu(h)$, and it is unitary exactly when $\nu(h) = 1$.
2. The space is a Hilbert direct sum of closed irreducible subspaces invariant under all $R(h)$, and each of them is equivalent, under a bounded invertible intertwining operator, to only finitely many of the others.

The sum need not be algebraic. If $\chi$ is unitary, then $\nu = 1$, every $R(h)$ is unitary, and the summands are irreducible unitary representations of $M(\mathbb{A})$.

## Depends on

- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md)
- [Automorphic forms, cusp forms and automorphic representations](automorphic-forms-and-automorphic-representations.md)
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for unitary and irreducible representations

## Proof depends on

- [Discreteness of the cuspidal spectrum](discreteness-of-the-cuspidal-spectrum.md), for the decomposition of $L^2_{\mathrm{cusp}}(M(k) \backslash M(\mathbb{A})^1)$ under $M(\mathbb{A})^1$
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md), for the compactness of $Z_M(k) \backslash (Z_M(\mathbb{A}) \cap M(\mathbb{A})^1)$: the compactness criterion applies to the identity component of $Z_M$, a torus with no proper parabolic subgroup, and its finite component group contributes a compact factor
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md), for the comparison of the integrals over $Z_M(\mathbb{A}) M(k) \backslash M(\mathbb{A})$ and $M(k) \backslash M(\mathbb{A})^1$
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for the decomposition of a unitary representation of a compact abelian group into its character spaces
- [Coefficient maps of square-integrable representations](../../lie-and-topological-representations/coefficients-of-square-integrable-representations.md), for Schur's lemma for unitary representations, in the splitting of the isotypic blocks and the comparison of multiplicities
- [Polar decomposition of a closed densely defined operator](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md), for the passage from bounded to unitary equivalence of irreducible unitary representations

## Expansion

First compare the statement with the cited page of Langlands. A good expansion separates the twist by $\nu^{-1}$, which makes the central character unitary, from the restriction to $M(\mathbb{A})^1$ and the splitting of the cuspidal spectrum by the characters of the compact group $Z_M(k) \backslash (Z_M(\mathbb{A}) \cap M(\mathbb{A})^1)$.

## Sources

- R. P. Langlands, "On the notion of an automorphic representation", in *Automorphic forms, representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1, American Mathematical Society, 1979, 203–207; author's version <https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/notion-ps.pdf>, p. 4 (not read; unverified), for the weighted space and its decomposition into irreducible invariant subspaces.
- The statement in this form, with the norm of the translations, and its proof are derived here.
