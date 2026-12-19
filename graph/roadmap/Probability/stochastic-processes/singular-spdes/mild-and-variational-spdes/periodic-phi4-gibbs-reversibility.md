# Gibbs invariance and reversibility for periodic Φ⁴₂

Use the [periodic Φ⁴₂ Markov semigroup](periodic-phi4-restart-and-markov.md) for the unit-noise equation with generator $\Delta-1$ and cubic drift $-:\!X^3\!:$. Let $E=\mathcal C^{-\alpha_0}(\mathbb T^2)$ for the exponent $0<\alpha_0<1/3$ used in the periodic solution. Denote by $\mu$ the centered massive periodic Gaussian free field with covariance $\tfrac12(1-\Delta)^{-1}$, the fixed-time law of the stationary linear field. Define the quartic Gibbs measure by

$$
\nu(d\phi)=\mathcal N^{-1}\exp\left(-\frac12\int_{\mathbb T^2}:\!\phi(z)^4\!:\,dz\right)\mu(d\phi),
$$

where Wick ordering is relative to $\mu$, the integral pairs the Wick distribution with the constant test function $1$, and $\mathcal N$ is the positive finite integral of the displayed exponential with respect to $\mu$ on the Borel space $E$. The normalized exponential is the density of the probability measure $\nu$ with respect to $\mu$. The mass term is in the Gaussian reference, not an additional term in the quartic potential.

The measure $\nu$ is invariant and reversible. In semigroup notation, for every $t\ge0$ and bounded Borel $f,g:E\to\mathbb R$,

$$
\int_E P_t f\,d\nu=\int_E f\,d\nu,
\qquad \int_E f\,P_tg\,d\nu=\int_E g\,P_tf\,d\nu .
$$

## Depends on

- [Borel sigma-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Expectation of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Restart and Markov property for periodic Φ⁴₂](periodic-phi4-restart-and-markov.md)
- [Wick-renormalized powers of the stationary 2D heat convolution](wick-renormalized-stochastic-convolution-on-t2.md) (Gaussian covariance and stationary quartic Wick power)

## Proof depends on

- [Restart and Markov property for periodic Φ⁴₂](periodic-phi4-restart-and-markov.md)

## Expansion

Record the Wick-quartic Gibbs density and its integrability with respect to the massive Gaussian reference. Distinguish existence of an invariant law by tightness of time averages from identification and symmetry of this specific Gibbs law. For the latter, state the identification of the shifted dynamics with the symmetric Dirichlet-form dynamics, on the full-measure set required for symmetry of the semigroup under $\nu$.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (1.1)–(1.2) and the identification and reversibility discussion citing [21], pp. 1204–1205. Here the polynomial is $a_3=1$, $a_0=a_1=a_2=0$. Equations (2.3)–(2.5), p. 1208, specify the stationary Gaussian reference.
- M. Röckner, R. Zhu, and X. Zhu, *Restricted Markov uniqueness for the stochastic quantization of $P(\Phi)_2$ and its applications*, J. Funct. Anal. 272 (2017), 4263–4303, [journal record](https://doi.org/10.1016/j.jfa.2017.01.023), §3.1 (Gibbs density and integrability), §3.3, Theorem 3.10 and the transition-semigroup symmetry argument immediately after its proof (author version [arXiv:1511.08030v2](https://arxiv.org/abs/1511.08030v2), pp. 13–14 and 18–22). The Gibbs normalization in the statement above is that of (1.2) in Tsatsoulis–Weber.
