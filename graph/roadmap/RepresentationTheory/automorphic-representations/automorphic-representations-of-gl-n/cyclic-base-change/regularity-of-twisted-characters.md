# Twisted characters of GLₙ are locally integrable functions

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, let $\sigma$ generate its Galois group, and let $n\ge1$. Call $g\in\mathrm{GL}_n(E)$ [$\sigma$-regular](twisted-orbital-integrals-on-gl-n.md) if its norm $\mathcal Ng$ is the class of a matrix with $n$ distinct eigenvalues.

1. The set of $\sigma$-regular elements is open in $\mathrm{GL}_n(E)$, its complement has Haar measure zero, and it is stable under multiplication by scalars $z\in E^\times$.
2. Let $\Pi$ be an irreducible admissible representation of $\mathrm{GL}_n(E)$ with $\Pi\simeq\Pi\circ\sigma$, and let $I_\sigma$ be its [canonical operator](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md), so $I_\sigma\Pi(g)=\Pi(\sigma(g))I_\sigma$. There is a locally integrable function $\Theta_{\Pi,\sigma}$ on $\mathrm{GL}_n(E)$ that is locally constant on the set of $\sigma$-regular elements, such that for every locally constant, compactly supported function $\phi$ on $\mathrm{GL}_n(E)$,

    $$
    \operatorname{tr}\bigl(\Pi(\phi)\,I_\sigma\bigr)=\int_{\mathrm{GL}_n(E)}\phi(g)\,\Theta_{\Pi,\sigma}(g)\,dg .
    $$

3. Every invertible operator $J$ on the space of $\Pi$ with $J\,\Pi(g)=\Pi(\sigma(g))\,J$ for all $g$ is $c\,I_\sigma$ for some $c\in\mathbb C^\times$, and $\phi\mapsto\operatorname{tr}(\Pi(\phi)J)$ is represented by $c\,\Theta_{\Pi,\sigma}$.

By 1 the values of $\Theta_{\Pi,\sigma}$ at the $\sigma$-regular elements are determined by the distribution in 2. They are the values used in Shintani's lifting condition.

## Depends on

- [Scalar normalization and descent of the cyclic intertwiner](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md), for the canonical operator
- [Twisted orbital integrals on GLₙ](twisted-orbital-integrals-on-gl-n.md), for $\sigma$-regular elements
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md)
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md), for item 1
- [The scaling homomorphism of an additive Haar measure](../../../../MeasureTheory/haar-measure/the-distributive-haar-character/the-scaling-homomorphism-of-an-additive-haar-mea.md), for the Haar measure of $\mathrm{GL}_n(E)$ in terms of the additive one, in item 1
- [Generation of the special linear group by elementary transvections](../../../../GroupTheory/linear-groups/generation-of-the-special-linear-group-by-elemen/generation-of-special-linear-groups-by-transvections.md), for the scaling factor of a matrix, in item 1
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for Schur's lemma, in item 3

## Expansion

- Source check: compare item 2 with Proposition 2.2 of Arthur and Clozel, including the normalization of the operator that is used there.
- The proof of item 2 needs pages for the regularity theorem for characters of non-connected p-adic groups, the twisted form of [Harish-Chandra's regularity theorem](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/harish-chandra-regularity-theorem-for-characters.md).

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §2.1, Proposition 2.2, p. 11, for item 2, and §1, pp. 8–9, for $\sigma$-regular elements. Items 1 and 3 are derived here.
