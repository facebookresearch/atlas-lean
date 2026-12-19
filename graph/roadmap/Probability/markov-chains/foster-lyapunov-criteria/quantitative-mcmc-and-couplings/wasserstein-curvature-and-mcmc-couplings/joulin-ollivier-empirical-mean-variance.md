# Variance of an empirical mean under positive coarse curvature

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws and uniformly positive coarse Ricci curvature at least $\kappa>0$. For the local Lipschitz variance scale $A(y)$ put $S_{\sup}=\sup_{y\in E} A(y)/\kappa<\infty$. Start the chain at $x\in E$ and use the empirical mean $\widehat\pi(f)$ of a Lipschitz $f:E\to\mathbb R$ with integer burn-in $T_0\ge0$ and sample count $T\ge1$. Then

$$
\operatorname{Var}_x\widehat\pi(f)\le
\frac{\|f\|_{\mathrm{Lip}}^2}{\kappa T}
\begin{cases}
 S_{\sup}, & T_0=0,\\
 \bigl(1+1/(\kappa T)\bigr)S_{\sup}, & T_0>0.
\end{cases}
$$

Here $\operatorname{Var}_x Y=\int^-(Y-\mathbb E_xY)^2\,d\mathbb P_x$ is the lower Lebesgue integral under the law started at $x$, possibly $+\infty$, not the variance under the invariant law. There is no Lipschitz assumption on the local variance proxy and no granularity bound in this statement.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Empirical mean of a Markov chain after burn-in](joulin-ollivier-empirical-mean-with-burn-in.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Variance after finitely many steps of a positively curved kernel](joulin-ollivier-variance-after-kernel-steps.md)
- [Markov property of the canonical Markov chain measure](../../../construction-of-markov-chains/markov-chain-measure-cond-distrib.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §1.2, p. 6, for the variance under the law started at $x$, and Theorem 2, Eq. (6), p. 7; §3.2, pp. 21–23, for the conditional-expectation argument and the distinct burn-in cases.
