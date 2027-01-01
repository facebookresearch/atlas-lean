# Termination and square integrability at infinity

At a negative energy $\lambda$, use $x=2\sqrt{-\lambda}\,r$, $k=2\ell+1$, and $j=\gamma/(2\sqrt{-\lambda})-(\ell+1)$. Let $v$ be the power-series solution of the Kummer equation with constant term one, and put $u(r)=x^{\ell+1}e^{-x/2}v(x)$. Then $u$ is square integrable near infinity with respect to $dr$ if and only if $j$ is a nonnegative integer. In that case the series terminates and

$$
v(x)=\binom{j+k}{j}^{-1}L_j^{(k)}(x).
$$

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Laguerre polynomial factor for a Coulomb radial state](laguerre-factor-for-coulomb-states.md)
- [Kummer's confluent hypergeometric function](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/confluent-hypergeometric.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md)
- [Terminating generalized hypergeometric series are finite sums](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-tsum-eq-finse.md)
- [Integrability of the scaled gamma integrand](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/integrable-on-rpow-mul-exp-neg-mul-ioi.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Exponential lower bound for nonterminating Kummer radial series](nonterminating-kummer-series-exponential-lower-bound.md)
- [Terminating coefficients of the regular Coulomb series](terminating-coulomb-series-coefficients.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md): for each radial factor $x^{\ell+1+i}e^{-x/2}$ in the terminating case, $0\le i\le j$, the gamma parameters for its square on $r>0$ are $a=2(\ell+1+i)+1$ and $s=2\sqrt{-\lambda}$.
- [Integrability of exponential polynomials on the half-line](../../../Analysis/control-theory/realization-theory/exponential-polynomials-that-do-not-decay-are-not-integrable.md): the single-exponent criterion on a tail $r=R+t$, $R>0$, $t\ge0$, with exponent $-2\sqrt{-\lambda}$ for $|x^{\ell+1}e^{-x/2}p(x)|^2$ (any polynomial $p$) and $2(1-2\varepsilon)\sqrt{-\lambda}$ for $|c x^{\ell+1}e^{(1/2-\varepsilon)x}|^2$ ($c>0$, $0<\varepsilon<1/2$).
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): $p=2$ for the finite sum and for addition of the polynomial correction.
- [A global big-O bound preserves integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md): comparison of squared moduli on the tail.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=281), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, p. 269, terminating and nonterminating cases following (10.67) in the proof of Theorem 10.10.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=280), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.4, pp. 268–269, (10.61) and the proof of Theorem 10.10: the substitution before (10.67), the normalized polynomial before (10.68) and the exponential comparison after (10.68).
