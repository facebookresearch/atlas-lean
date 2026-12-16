# Uniform self-averaging for Gaussian sphere tilts

Each pure-spin Gaussian component self-averages under the generic tilted sphere measure with an error of order $\sqrt v$, uniformly in the dimension and the original measure.

Use the processes $g_p$, random tilt $g_v$, tilted measure $\nu_{g_v}$, and expectations $\langle\cdot\rangle$, $\mathbb E_g$, and $\mathbb E_x$ from [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md).

**Lemma (Panchenko, 2007, Lemma 1).** For every integer $p\ge1$, there is a constant $L_p$ depending only on $p$ such that, for every $N\ge1$, every probability measure $\nu$ on $S^{N-1}$, and every $v\ge1$,

$$
\mathbb E_x\mathbb E_g\left\langle
\left|g_p(z)-\mathbb E_g\langle g_p(z)\rangle\right|
\right\rangle
\le L_p\sqrt v.
$$

## Depends on

- [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md): the Gaussian processes and tilted replica measure

## Proof depends on

- [Convex derivative stability under pointwise errors](convex-derivative-stability-bound.md): comparison of derivatives of the random and averaged log-partition functions
- [Gaussian integration by parts and spin-glass interpolation derivative](../interpolation-and-cavity-methods/gaussian-integration-by-parts-and-sk-interpolation.md): the derivative identity for the averaged log-partition function
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): uniform control of the random log-partition function around its expectation

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Lemma 1, equation (4), and proof through equation (8), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
