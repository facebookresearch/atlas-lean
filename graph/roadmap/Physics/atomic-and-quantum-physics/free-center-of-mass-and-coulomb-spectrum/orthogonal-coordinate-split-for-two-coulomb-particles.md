# Orthogonal coordinate split for two Coulomb particles

For $x_1,x_2\in\mathbb R^3$ and $\gamma\in\mathbb R$, consider $H=-\Delta_{x_1}-\Delta_{x_2}-\gamma/|x_1-x_2|$ on $H^2(\mathbb R^6)$ in complex $L^2(\mathbb R^6)$. In the orthogonal coordinates

$$y_1=(x_1+x_2)/\sqrt2,\qquad y_2=(x_2-x_1)/\sqrt2,$$

the unitary change of variables turns $H$ into

$$-\Delta_{y_1}+\left(-\Delta_{y_2}-\frac{\gamma}{\sqrt2\,|y_2|}\right).$$

The free term acts on the center coordinate; the interaction acts only on the relative coordinate. The kinetic normalization is $-\Delta$ for each particle.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order two, exponent two and dimension six for both real and imaginary parts.

## Proof depends on

- [Laplacian comp linear Isometry Equiv](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-comp-linear-isometry-equiv.md): the six-dimensional kinetic operator is the negative Euclidean Laplacian; its two three-dimensional blocks remain decoupled after the orthogonal rotation.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): absolute determinant one preserves Lebesgue measure and hence the spatial norm.

## Expansion

Attach the Sobolev-domain invariance of the orthogonal coordinate change in (11.2)–(11.4), pp. 275–276, e.g. by the Fourier realization (7.31)–(7.32), p. 198.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=287), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, (11.2)–(11.4), pp. 275–276, with §7.3, (7.28)–(7.32), pp. 197–198.
