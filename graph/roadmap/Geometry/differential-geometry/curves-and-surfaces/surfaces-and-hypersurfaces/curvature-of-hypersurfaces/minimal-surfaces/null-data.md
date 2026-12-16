# Immersions from holomorphic null data

A holomorphic triple $P$ on a disc supplies three harmonic functions by taking real parts of its primitives. What turns those functions into conformal coordinates for a minimal immersion is an algebraic condition on $P$, not holomorphicity alone. Use $z=u+iv$ and the complex **bilinear** dot product for the null equation, reserving $|P|^2=\sum |P_j|^2$ for squared length.

## Expansion

- For $X=\operatorname{Re}\int P\,dz$ one has $X_u=\operatorname{Re}P$ and $X_v=-\operatorname{Im}P$. The equation $P\cdot P=0$ is equivalent to these two real vectors being orthogonal and equally long. At a null point their common squared length is $|P|^2/2$; rank is two if $P\ne0$ and zero otherwise.
- On a simply connected plane domain the real and imaginary parts of each $P_j\,dz$ are closed by the Cauchy–Riemann equations. Their integrals vanish on null-homotopic loops, so integration from a base point gives complex primitives with derivative $P$. Changing their constants only translates $X$. On any connected plane domain two integration paths with the same endpoints differ by a closed path after reversing one of them. Thus the real integral is single-valued exactly when $\operatorname{Re}\oint_\gamma P\,dz=0$ for every piecewise smooth closed path $\gamma$; a complex primitive requires the full periods to vanish.
- For holomorphic scalar functions $f,g$, set $P=\tfrac12 f(1-g^2,\ i(1+g^2),\ 2g)$. The sum of its component squares vanishes, and the conformal metric coefficient is $E=|f|^2(1+|g|^2)^2/4$. With $g$ finite and $f$ nowhere zero, $X$ is an immersion, an embedding on sufficiently small discs. Its components are harmonic: differentiate the Cauchy–Riemann equations for each primitive and cancel the mixed partials of its imaginary part. Hence each such sheet is minimal. This does not assert injectivity on the whole domain.
- The parameter orientation gives $N=(2\operatorname{Re}g,2\operatorname{Im}g,|g|^2-1)/(1+|g|^2)$. Thus this normal depends only on $g$; the complex phase of $f$ affects the tangent frame but not the oriented normal.
- Put $q=fg'$. Taking normal components of $X_{uu}=\operatorname{Re}P'$, $X_{uv}=-\operatorname{Im}P'$ and $X_{vv}=-X_{uu}$ gives $b_{uu}=-\operatorname{Re}q$, $b_{uv}=\operatorname{Im}q$, $b_{vv}=\operatorname{Re}q$. Consequently $K=-|q|^2/E^2=-16|g'|^2/(|f|^2(1+|g|^2)^4)$, which can vanish at a regular point where $g'=0$.

## Depends on

- [Harmonic position in conformal parameters](harmonic-position.md)
- [Integration of a derivative along a complex path](../../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)

## Proof depends on

- [Injectivity of the differential and the local immersion form](../../../../differentiable-manifolds/differential-topology/immersions/immersion-at-of-injective-mfderiv.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, 2022 final, III(3a–d), p. 370 and solution pp. 398–401 (construction on the disc, induced forms and Gauss curvature). The mixed and last normal coefficients above follow from $X_{uv}$ and $X_{vv}=-X_{uu}$ with the displayed orientation.
- Reyer Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), 2017, §4.2, Theorem 4.7, pp. 52–53 (closed-path test for path independence); §10.3, Proposition 10.14 and Theorem 10.15, p. 131 (closed forms on null-homotopic loops and exactness on simply connected domains). Apply these results componentwise.
