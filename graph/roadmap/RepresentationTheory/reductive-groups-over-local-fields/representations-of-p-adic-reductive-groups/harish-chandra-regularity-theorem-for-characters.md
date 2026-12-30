# Harish-Chandra's regularity theorem for characters of p-adic reductive groups

Let $F$ be a non-archimedean local field of characteristic zero, $\mathbf G$ a connected reductive group over $F$ and $G=\mathbf G(F)$, with a Haar measure $dg$. Let $\pi$ be an irreducible admissible representation of $G$.

There is a locally integrable function $\Theta_\pi$ on $G$ that is locally constant on the set of regular semisimple elements of $G$ and represents the [distribution character](smooth-representations-of-p-adic-groups.md) of $\pi$: for every locally constant, compactly supported function $f:G\to\mathbb C$,

$$
\operatorname{tr}\pi(f)=\int_G f(g)\,\Theta_\pi(g)\,dg .
$$

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md), for admissible representations and their distribution characters
- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for connected reductive groups
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../automorphic-representations/trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for regular semisimple elements
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

None listed yet: the steps are named under Expansion.

## Expansion

- Source check: compare the hypotheses on the field and the group with Theorem 16.3 of Harish-Chandra's notes.
- The proof needs pages for the local expansion of the character near a semisimple element in terms of Fourier transforms of nilpotent orbital integrals on the Lie algebra, and for the local integrability of these Fourier transforms.

## Sources

- Harish-Chandra, *Admissible Invariant Distributions on Reductive p-adic Groups*, notes by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, American Mathematical Society, 1999, Theorem 16.3.
