# The unitary dilation group and its generator

The normalized spatial dilations form a strongly continuous one-parameter unitary group: they preserve the $L^2$ inner product, $U(s)U(t)=U(s+t)$, $U(s)^{-1}=U(-s)$, and $U(s)\psi\to\psi$ in norm as $s\to0$ for each $\psi\in L^2(\mathbb R^n)$. On a Schwartz function $\psi$ (smooth, with all polynomially weighted derivatives bounded), its generator in the convention $U(s)=e^{-isD}$ acts by

$$ D\psi=i\left.\frac{d}{ds}U(s)\psi\right|_{s=0}=-i\left(x\cdot\nabla\psi+\frac n2\psi\right). $$

This formula specifies its action on Schwartz functions, not its maximal domain.

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md): the action of $U(s)$ on complex $L^2(\mathbb R^n,dx)$ for $n\ge 1$.
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): differentiation in the real parameter with values in $L^2$.
- [Strongly continuous unitary representation](../../../Analysis/operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md): the group law and norm continuity of each orbit for the additive group $\mathbb R$.
- [Schwartz functions and their seminorm topology](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): the bounds on polynomially weighted derivatives.
- [Infinitesimal generator of a one-parameter unitary group](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md): the two-sided norm derivative at zero and the factor $i$ in the definition of $D$.
- [The unitary exponential of a self-adjoint operator](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): the spectral calculus definition of $e^{-isD}$ for self-adjoint $D$.

## Proof depends on

- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): multiplication of the real scale and normalization factors under composition.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the Jacobian weight for $x\mapsto e^{-s}x$ in the inner product.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): density of complex test functions for $p=2$ and Lebesgue measure.
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the pointwise derivative of $s\mapsto\psi(e^{-s}x)$ in real and imaginary parts.
- [Mean-value bound for a continuously differentiable path](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md): a bound on the pointwise difference quotient by the supremum of the derivative norm.
- [Integrability from polynomial decay](../../../Analysis/partial-differential-equations/elliptic-equations/ornstein-uhlenbeck-uniqueness/integrable-of-poly-decay.md): integrability of the majorant $(1+|x|)^{-n-2}$.
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): convergence of the integrals of the squared errors for test functions and Schwartz functions.

## Expansion

- Strong continuity at zero of the normalized dilations on $L^2(\mathbb R^n)$.
- Convergence of $(U(s)\psi-\psi)/s$ in $L^2$ as $s\to0$ for every Schwartz function $\psi$.
- Stone's theorem for weakly continuous one-parameter unitary groups (Teschl, §5.1, Theorem 5.3, pp. 147–148).

## Related topics

- [Fourier transform of mixed partial derivatives of a Schwartz function](../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md): the angular-frequency multiplier $i\xi_j$ for $\partial_{x_j}$ in $n$ dimensions.
- [Coordinate translation generator and its spectral type](../../../Analysis/operator-theory/integral-and-multiplication/coordinate-generators-and-free-momentum/coordinate-translation-generator-and-its-spectral-type.md): the momentum convention $P_j=-i\partial_{x_j}$ on $\mathcal S(\mathbb R^3)$.
- [Mellin diagonalization of the dilation generator](../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/radial-mellin-analysis-of-free-propagation/mellin-diagonalization-of-the-dilation-generator.md): the representation of $D$ as multiplication by the Mellin variable.
- [Incoming and outgoing dilation subspaces](../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/radial-mellin-analysis-of-free-propagation/incoming-and-outgoing-dilation-subspaces.md): the spectral projections of $D$ onto the negative and positive half-lines.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), AMS Graduate Studies in Mathematics 157, §10.2, p. 259, statement following (10.8) and generator (10.9), using the momentum convention §8.1, (8.4), p. 208.
