# Algebraicity of the Brauer group of Skorobogatov's surface

Work over $\mathbb Q$ with Skorobogatov's specific bielliptic surface. Let $C$ and $E$ be the smooth projective curves given by

$$
C:\quad u^2=3(t^4-54t^2-117t-243),\qquad E:\quad v^2=x^2+1,\quad w^2=x^2+2.
$$

Let $f:Y=C\times E\to X$ be the quotient by the involution negating $u,v,w$ and fixing $t,x$.

Every class in the cohomological Brauer group of $X$ is algebraic:

$$
\operatorname{Br}(X)=\operatorname{Br}_1(X)=\ker\bigl(\operatorname{Br}(X)\to\operatorname{Br}(X_{\overline{\mathbb Q}})\bigr).
$$

## Depends on

- [Skorobogatov's bielliptic surface construction](skorobogatov-bielliptic-surface-construction.md), for the quotient construction
- [Cohomological and Azumaya Brauer groups of a scheme](../hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md), for $\operatorname{Br}$ and $\operatorname{Br}_1$

## Proof depends on

- [The Kummer sequence is exact on the étale site](../../../../AlgebraicGeometry/grothendieck-topologies/cyclic-etale-coverings/kummer-sequence-is-exact.md), for the étale cohomology comparison with torsion coefficients
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md), for the Hochschild–Serre spectral sequence and restriction to geometric cohomology, not for a computation of its image
- The remaining inputs are the Galois action on the torsion of the geometric Néron–Severi group and the comparison with the geometric Brauer group for this quotient.

## Expansion

- Compute the torsion of the geometric Néron–Severi group as a Galois module from the double cover and the genus-one factors over the algebraic closure.
- Relate this torsion to the geometric Brauer group and rule out nonzero invariant geometric Brauer classes for this surface.

## Sources

- B. Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=262), Graduate Studies in Mathematics 186 (2017), §8.6.1, Theorem 8.6.1, Definition 8.6.2 and the example following Warning 8.6.3, pp. 248–249, for the bielliptic quotient and the affine equation.
- D. Harari and A. N. Skorobogatov, [*Non-abelian Cohomology and Rational Points*](https://www.ma.imperial.ac.uk/~anskor/HS_CM.pdf#page=25), Compositio Mathematica 130 (2002), §5.1, p. 265, for the choice of the double cover, and p. 266, the paragraph immediately after the proof of Proposition 5.1, for $\operatorname{Br}(X)=\operatorname{Br}_1(X)$.
- A. N. Skorobogatov, [*Beyond the Manin obstruction*](https://arxiv.org/pdf/alg-geom/9711006v1#page=2), MPI preprint 97-101 (1997), §2, pp. 2–3, (2.1), and S. Siksek's appendix, (A.2), p. 14, for the coordinate convention for the double cover and the quartic.
