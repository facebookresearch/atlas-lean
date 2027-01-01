# Lin–Wei robust inference for misspecified Cox models

When the proportional hazards model is misspecified, the partial likelihood estimator still converges to a well-defined limit and is asymptotically normal, and a robust sandwich variance built from score residuals gives valid inference.

**Theorem (Lin–Wei).** Let $(X_i, \Delta_i, Z_i)$, $i = 1, \dots, n$, be i.i.d. right-censored observations over $[0, \tau]$ with bounded covariates, continuous observation times (no ties) and $\mathbb{P}(X \ge \tau) > 0$, so that $s^{(0)}(t, b) > 0$ on $[0, \tau]$ for all $b$; let $\hat\beta$ maximize the Cox partial likelihood (with $\hat\beta = 0$ when there is no finite maximizer, an event of vanishing probability), with no assumption that the true hazard has proportional hazards form. Suppose the limiting score $u(b) = \mathbb{E}\int_0^\tau (Z - e(t, b))\, dN(t)$, with $e(t, b) = s^{(1)}(t, b)/s^{(0)}(t, b)$ and $s^{(k)}(t, b) = \mathbb{E}[\mathbf{1}\{X \ge t\}Z^{\otimes k}e^{b^\top Z}]$, has a unique zero $\beta^\ast$ at which $A = -\partial u/\partial b$ is nonsingular. Then $\hat\beta \to \beta^\ast$ in probability and

$$
\sqrt{n}\,(\hat\beta - \beta^\ast) \rightsquigarrow N\bigl(0, A^{-1}BA^{-1}\bigr), \qquad B = \operatorname{Var}\bigl(W_i\bigr),
$$

where $W_i = \int_0^\tau (Z_i - e(t, \beta^\ast))\,\bigl(dN_i(t) - \mathbf{1}\{X_i \ge t\}e^{\beta^{\ast\top}Z_i}\, d\Lambda^\ast(t)\bigr)$ and $d\Lambda^\ast(t) = \mathbb{E}\,dN(t)/s^{(0)}(t, \beta^\ast)$. The empirical sandwich estimator obtained by replacing $W_i$ with score residuals $\hat W_i$ and $A$ with the observed information divided by $n$ is consistent for $A^{-1}BA^{-1}$.

## Expansion

The node needs: locally uniform convergence of $n^{-1}$ times the sum of the log partial likelihood and $\log n$ times the number of events to a concave limit with maximizer $\beta^\ast$ (consistency via concavity); an i.i.d. representation of $n^{-1/2}U(\beta^\ast)$ as $n^{-1/2}\sum_i W_i + o_P(1)$, using the functional delta method for the ratio $S^{(1)}/S^{(0)}$; a Taylor expansion of the score with the observed information converging to $A$; and consistency of the sandwich estimator by plugging in $\hat\beta$ and the Breslow estimator. Under correct specification $B = A$ and the usual model-based variance is recovered.

## Depends on

- [Asymptotic normality of the Cox estimator](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-theory-of-the-cox-model/part-09/tendsto-in-distribution-cox-mple-gaussia-2.md)
- [Sandwich covariance with a rank-one meat](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/estimating-equations-and-misspecified-models/sandwich-covariance-integral-rank-one.md)

## Proof depends on

- [Asymptotic normality of the Cox estimator](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-theory-of-the-cox-model/part-09/tendsto-in-distribution-cox-mple-gaussia-2.md)
- [Sandwich covariance with a rank-one meat](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/estimating-equations-and-misspecified-models/sandwich-covariance-integral-rank-one.md)

## Sources

- D. Y. Lin and L. J. Wei, "The robust inference for the Cox proportional hazards model", *Journal of the American Statistical Association*, 1989, Section 2, <https://doi.org/10.1080/01621459.1989.10478874>.
