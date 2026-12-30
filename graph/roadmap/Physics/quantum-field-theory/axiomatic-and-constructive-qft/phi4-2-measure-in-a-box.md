# Nelson's bound: the $\phi^4_2$ measure in a box

Let $d=2$, $m>0$, $\lambda>0$ and let $\Lambda\subset\mathbb R^2$ be a bounded box. Let $V_{\Lambda,\kappa}=\lambda\int_\Lambda:\!\phi_\kappa(x)^4\!:_C\,dx$ be the [interaction with cutoff $\kappa$](cutoff-phi4-measure-in-a-box.md) without counterterms.

1. There is a random variable $V_\Lambda$ such that $V_{\Lambda,\kappa}$ converges to $V_\Lambda$ in $L^p(\mu_C)$ as $\kappa\to\infty$, for every $p$ with $1\le p<\infty$.
2. (Nelson's bound.) For every $p$ with $1\le p<\infty$

    $$
    \sup_{\kappa\ge1}\int e^{-pV_{\Lambda,\kappa}}\,d\mu_C<\infty ,
    $$

    and $e^{-V_{\Lambda,\kappa}}$ converges to $e^{-V_\Lambda}$ in $L^p(\mu_C)$ as $\kappa\to\infty$.

So with $Z_\Lambda=\int e^{-V_\Lambda}\,d\mu_C\in(0,\infty)$ the probability measure $d\nu_\Lambda=Z_\Lambda^{-1}e^{-V_\Lambda}\,d\mu_C$ is defined for every coupling $\lambda>0$. It is the $\phi^4_2$ measure in the box $\Lambda$ with the covariance $C$ of the whole plane.

For a fixed cutoff $V_{\Lambda,\kappa}\ge-6\lambda c_\kappa^2|\Lambda|$, where $c_\kappa$ is the variance of $\phi_\kappa(x)$. As [$c_\kappa\to\infty$](regularized-covariance-in-two-dimensions.md), this gives no lower bound for $V_\Lambda$.

## Depends on

- [Cutoff $\phi^4$ measure in a box](cutoff-phi4-measure-in-a-box.md)
- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)

## Proof depends on

- [The free covariance in two dimensions and its regularizations](regularized-covariance-in-two-dimensions.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../../Probability/stochastic-processes/singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md), for the covariance of Wick powers and for the comparison of $L^p$ norms in the fourth chaos
- [Uniform integrability equivalences](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/scheff-s-lemma/uniform-integrable-tfae-of-tendsto-in-me.md), for the convergence of the exponentials
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the integral of $e^{-pV}$ in terms of the probabilities of $V\le-t$
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for the difference of the fourth powers of the covariances

## Expansion

A good expansion first proves $\|V_{\Lambda,\kappa}-V_\Lambda\|_2=O(\kappa^{-1/8})$. The argument of Nelson then combines the lower bound at a cutoff that depends on $t$ with the tail bound for the difference, to estimate the probability of $V_{\Lambda,\kappa}\le-t$.

## Sources

- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, §8.6, for the integrability of the exponential of the interaction in two dimensions.

The proof for this cutoff and for the indicator function of a box is derived here.
