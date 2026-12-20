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

## Expansion

Attach the eventual fixed-sign coefficient lower bound and comparison, after modifying finitely many terms, with an exponential of rate greater than one half in the nonterminating case, §10.4, p. 269.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=281), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, p. 269, terminating and nonterminating cases following (10.67) in the proof of Theorem 10.10.
