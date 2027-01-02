# Gaussian highest orbital weight

Let $\psi_{0,0}(x)=\pi^{-3/4}e^{-|x|^2/2}$. For every integer $\ell\ge0$ the wave function

$$\psi_{\ell,\ell}(x)=\frac{(x_1+i x_2)^\ell}{\sqrt{\ell!}}\,\psi_{0,0}(x)$$

has norm one and belongs to $\mathcal H_{\ell,\ell}$. In particular it has third component $+\ell$ and is annihilated by $L_+$.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Shifts and norms on a joint orbital weight](shifts-and-norms-on-a-joint-orbital-weight.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Segal–Bargmann–Fock space](../../../Analysis/harmonic-analysis/time-frequency-representations/segal-bargmann-fock-space.md): its one-variable normalized monomial, rescaled by $x_1+i x_2=\sqrt{\pi}\,w$, gives the planar Gaussian squared norm $\ell!$ of $(x_1+i x_2)^\ell$ with measure $\pi^{-1}e^{-(x_1^2+x_2^2)}\,dx_1\,dx_2$.
- [Commutators of $x_+ = x_1 + i x_2$ with orbital angular momentum](x-plus-orbital-angular-momentum-commutators.md)
- [Derivative of the Gaussian](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md): the coordinate derivatives of $\psi_{0,0}$ use $a=1/2$.
- [Multiplication by $x_+$ raises the highest orbital weight](x-plus-on-highest-orbital-weights.md)
- [Tonelli for products](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md): the planar and third-coordinate factors of the squared modulus.
- [The radial factor in the plane integral](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)

## Expansion

Link a proof of the three-dimensional norm identity $\|(x_1+i x_2)^\ell\psi_{0,0}\|_2^2=\ell!$ for every integer $\ell\ge0$, including the measure conversion under $x\mapsto(x_1+i x_2,x_3)$ and the case $\ell=0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=224), AMS Graduate Studies in Mathematics 157, §8.2, p. 212, (8.30), the $x_+$ identities in (8.31), the positive-weight choice in (8.32), and the normalization statement after (8.33).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.2, pp. 210–212, (8.18), (8.22), (8.25)–(8.26), (8.30)–(8.32), for the operators, joint weights and Gaussian convention. The zero-weight check and the factorial norm calculation are derived here.
- Mathlib, [`Complex.integral_rpow_mul_exp_neg_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Gamma.lean#L79), for the planar moment with $p=2$ and $q=2\ell$, and [`Real.Gamma_nat_eq_factorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L422), for the value of $\Gamma(\ell+1)$.
