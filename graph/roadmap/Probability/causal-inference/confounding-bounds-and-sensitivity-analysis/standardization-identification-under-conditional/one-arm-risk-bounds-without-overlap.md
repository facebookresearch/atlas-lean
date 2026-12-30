# Bounds on one intervention risk without overlap

For a fixed binary assignment arm, the observed strata where that arm occurs contribute a known amount to its population risk under consistency and conditional exchangeability. The remaining strata contribute at least zero and at most their population mass.

Let $p$ be a probability table on $S\times\{0,1\}^2$ for finite $S$, with entries for stratum $X$, assignment $T$ and observed outcome $Y$. Fix $t\in\{0,1\}$. Write $K_t,M_t,a_{xt},w_x$ for the [supported risk sum, missing arm mass, arm cell mass and stratum mass](supported-risk-sum-and-missing-arm-mass.md). Let $Q$ be any law of $(X,T,Y(0),Y(1))$ with real-valued potential outcomes such that $(X,T,\mathbf 1\{Y(T)=1\})$ has law $p$ and $Y(t)$ is conditionally independent of $T$ given $X$. Without assuming overlap, the population risk under assignment $t$ satisfies

$$
K_t\le Q(Y(t)=1)\le K_t+M_t.
$$

## Proof

For $w_x>0$ let $r_t(x)=Q(Y(t)=1\mid X=x)$. Decomposing over the fibres $\{X=x\}$ of the finite covariate, $Q(Y(t)=1)$ is the sum of $w_x r_t(x)$ over the strata with $w_x>0$. If $a_{xt}>0$, exchangeability lets us condition on $T=t$ without changing $r_t(x)$, and consistency gives $r_t(x)=p_{xt1}/a_{xt}$. The supported terms in the sum of $w_x r_t(x)$ therefore contribute $K_t$. On the remaining positive-weight strata, $0\le r_t(x)\le1$, so their contribution is between zero and $M_t$. Zero-weight strata contribute nothing. These are bounds on a population risk, not confidence limits from a sample.

## Sources

- S. Khan, M. Saveski and J. Ugander, [*Off-policy Evaluation Beyond Overlap: Sharp Partial Identification Under Smoothness*](https://proceedings.mlr.press/v235/khan24b.html), ICML 2024, §§3–4: equation (1) splits a single policy value over supported and unsupported regions. For the bounded-response class in equation (2), the population bounds are expressed as an infimum and a supremum. Specializing the supported/unsupported split to a fixed arm, a finite covariate and binary outcomes gives the two inequalities above. The endpoint witnesses in the expansion are a separate finite-table construction; no Lipschitz condition is used.
- P. Ding, [*A First Course in Causal Inference*, public lecture notes](https://arxiv.org/pdf/2305.18793v1), Chapter 10, Theorem 10.1, and the overlap discussion after Theorem 11.2. Section 18.2 illustrates subtracting bounds for two means under different assumptions; it is not a source for the joint attainability construction in the expansion.
