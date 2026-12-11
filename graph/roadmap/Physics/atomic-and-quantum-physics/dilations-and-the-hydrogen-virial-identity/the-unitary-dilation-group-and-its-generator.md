# The unitary dilation group and its generator

The normalized spatial dilations form a strongly continuous one-parameter unitary group: they preserve the $L^2$ inner product, $U(s)U(t)=U(s+t)$, $U(s)^{-1}=U(-s)$, and $U(s)\psi\to\psi$ in norm as $s\to0$ for each $\psi\in L^2(\mathbb R^n)$. On a Schwartz function $\psi$ (smooth, with all polynomially weighted derivatives bounded), its generator in the convention $U(s)=e^{-isD}$ acts by

$$ D\psi=i\left.\frac{d}{ds}U(s)\psi\right|_{s=0}=-i\left(x\cdot\nabla\psi+\frac n2\psi\right). $$

This formula specifies its action on Schwartz functions, not its maximal domain.

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Strongly Continuous Unitary Representation](../../../Analysis/not-yet-classified/covariant-representation/strongly-continuous-unitary-representati.md): here the parameter group is the additive real line acting on complex $L^2$.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Expansion

Attach the norm-limit argument giving strong continuity on the whole Hilbert space and the generator derivative on Schwartz functions in (10.8)–(10.9), p. 259.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), AMS Graduate Studies in Mathematics 157, §10.2, p. 259, statement following (10.8) and generator (10.9), using the momentum convention §8.1, (8.4), p. 208.
