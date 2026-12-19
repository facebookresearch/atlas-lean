# Orthogonal coordinate split for two Coulomb particles

For $x_1,x_2\in\mathbb R^3$ and $\gamma\in\mathbb R$, consider $H=-\Delta_{x_1}-\Delta_{x_2}-\gamma/|x_1-x_2|$ on $H^2(\mathbb R^6)$ in complex $L^2(\mathbb R^6)$. In the orthogonal coordinates

$$y_1=(x_1+x_2)/\sqrt2,\qquad y_2=(x_2-x_1)/\sqrt2,$$

define $(U\psi)(y_1,y_2)=\psi((y_1-y_2)/\sqrt2,(y_1+y_2)/\sqrt2)$. This unitary on $L^2(\mathbb R^6)$ maps $H^2(\mathbb R^6)$ onto itself. On that domain $UHU^{-1}$ equals

$$-\Delta_{y_1}+\left(-\Delta_{y_2}-\frac{\gamma}{\sqrt2\,|y_2|}\right).$$

The free term acts on the center coordinate; the interaction acts only on the relative coordinate. The kinetic normalization is $-\Delta$ for each particle.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order two, exponent two and dimension six for both real and imaginary parts.

## Proof depends on

- [Laplacian comp linear Isometry Equiv](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-comp-linear-isometry-equiv.md): apply the classical identity to smooth test functions; the weak-derivative change of variables below gives the conjugation on the full domain.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): absolute determinant one preserves Lebesgue measure and hence the spatial norm.
- [Weak derivative](../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): change variables by the orthogonal map in the test-function identity. The chain rule on smooth compactly supported tests expresses each pulled-back first or second weak derivative as a finite linear combination of the original derivatives composed with this map. These are in $L^2$; applying the inverse map gives equality of the $H^2$ domains.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=287), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, (11.2)–(11.4), pp. 275–276, with §7.3, (7.28)–(7.32), pp. 197–198. The test-function argument verifies the domain passage; §11.1 displays the coordinate split.
