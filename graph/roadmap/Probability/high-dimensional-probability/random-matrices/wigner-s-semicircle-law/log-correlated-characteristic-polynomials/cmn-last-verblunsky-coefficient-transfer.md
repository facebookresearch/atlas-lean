# Tight transfer after the last Verblunsky coefficient

Fix $\beta>0$ and take a single sequence of independent rotationally invariant Verblunsky coefficients $\alpha_j$, $j\ge 0$, with $|\alpha_j|^2\sim\operatorname{Beta}(1,\beta(j+1)/2)$. Write $\Phi_k^*$ for the reversed monic polynomials given by the [Szegő recurrence](circular-beta-ensemble-and-prufer-phases.md) for this sequence, starting with $\Phi_0^*=1$.

For each $N\ge 1$, retain $\alpha_0,\ldots,\alpha_{N-2}$ and use a coefficient uniform on the unit circle and independent of the retained coefficients at the last step. Let $X_N$ be the resulting degree-$N$ reversed polynomial, with the circular $\beta$-ensemble characteristic-polynomial law, and let $\mathbb U'_N=\{z\in\mathbb U:X_N(z)\ne 0\}$, where $\mathbb U$ is the unit circle. The logarithms are normalized to vanish at zero and use radial boundary values on the circle where defined.

For every $\sigma\in\{1,i,-i\}$ the following family has tight laws on the real line:

$$
\left(\sup_{z\in\mathbb U'_N}\operatorname{Re}(\sigma\log X_N(z))
-\sup_{z\in\mathbb U}\operatorname{Re}(\sigma\log\Phi_{N-1}^*(z))\right)_{N\ge 1}.
$$

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Tightness on the real line](../../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Maximum modulus principle](../../../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Sources

- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the CβE field*, Duke Math. J. 167 (2018), 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016), read in [arXiv:1607.00243v2](https://arxiv.org/abs/1607.00243v2), §2.1, pp. 8–10, equation (2.2), Lemma 2.1 and its proof.
