# Uniform sample-point consistency via conditional Bernstein bounds

Use the manifold, sampling law $d\mu=p\,dV$, profile $\eta$ and operators of the
[unnormalized epsilon graph comparison](epsilon-graph-comparison-parameters.md).
Let $X_1,\ldots,X_n$ be independent with law $\mu$ and fix a real $f\in C^3(M)$
before sampling. Use ambient Euclidean distances and evaluate the graph operator
on the restriction of $f$ to the sample:

$$
L_\varepsilon f(X_i)=\frac{1}{n\varepsilon^{m+2}}\sum_{j=1}^n
\eta\left(\frac{|X_i-X_j|}{\varepsilon}\right)(f(X_i)-f(X_j)).
$$

Write $\sigma=\int_{\mathbb R^m} z_1^2\eta(|z|)\,dz$ and
$\Delta_p f=-(2p)^{-1}\operatorname{div}(p^2\nabla f)$. For sufficiently small
$\varepsilon>0$ with $2\varepsilon < \min\{1,i_0,K^{-1/2},R/2\}$ and every
$\varepsilon\le t\le\varepsilon^{-1}$,

$$
\mathbb P\left(\max_{1\le i\le n}
|L_\varepsilon f(X_i)-\sigma\Delta_p f(X_i)|\ge C_f t\right)
\le 2n\exp(-c n t^2\varepsilon^{m+2}).
$$

The constants $c,C_f>0$ are independent of $n,t,\varepsilon$. The dependence on $f$
enters through local $C^3$ bounds and a Lipschitz bound in $C_f$. The maximum is over
the sampled points, not over a class of functions. No auxiliary transport parameters
are required.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Bias of the ambient epsilon kernel at a manifold point](bias-of-the-ambient-epsilon-kernel-at-a-manifold-point.md)
- [Joint law of a finite independent family of random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md): the sample has law $\mu^{\otimes n}$.
- [Measurable functions of independent random variables are independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Bernstein's inequality](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md): center the other $n-1$ summands with the observation point fixed.
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md): integrate the conditional estimate over the observation point.
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): take a union over rows, which need not be independent.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=17), Theorem 3.3, (3.11), and Lemmas 3.4–3.5, pp. 17–18, using Lemma 3.1, p. 16 (not read; unverified).

The uniform sample-point estimate is derived here.
