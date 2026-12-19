# Gaussian-to-exponential concentration of an empirical mean

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws, uniformly positive coarse Ricci curvature at least $\kappa>0$, and finite, positive granularity $\sigma_\infty$. Let $S_{\sup}=\sup_{y\in E} A(y)/\kappa$, where $A(y)$ is the local Lipschitz variance scale. Start the chain at $x\in E$, and for a Lipschitz $f:E\to\mathbb R$ of positive Lipschitz seminorm form the empirical mean $\widehat\pi(f)$ with integer burn-in $T_0\ge0$ and sample count $T\ge1$. Put

$$
V^2=\frac{1}{\kappa T}\left(1+\frac{T_0}{T}\right)S_{\sup},\qquad
r_{\max}=\frac{4\kappa T V^2}{3\sigma_\infty}.
$$

For $0<V^2<\infty$ and $r>0$, the two-sided bounds around the mean of this run are

$$
\mathbb P_x\bigl(\lvert\widehat\pi(f)-\mathbb E_x\widehat\pi(f)\rvert
   \ge r\|f\|_{\mathrm{Lip}}\bigr)\le
\begin{cases}
2\exp\!\bigl(-r^2/(16V^2)\bigr),&0<r<r_{\max},\\
2\exp\!\bigl(-\kappa T r/(12\sigma_\infty)\bigr),&r\ge r_{\max}.
\end{cases}
$$

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Granularity of a Markov kernel](ollivier-markov-kernel-granularity.md)
- [Empirical mean of a Markov chain after burn-in](joulin-ollivier-empirical-mean-with-burn-in.md)

## Proof depends on

- [Finite-step Laplace estimate for empirical-mean concentration](joulin-ollivier-finite-step-laplace-bound.md)
- [Markov's inequality](../../../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Markov property of the canonical Markov chain measure](../../../construction-of-markov-chains/markov-chain-measure-cond-distrib.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §1.2, Theorem 4, Eq. (8), p. 9, for the weak comparison in the event and the endpoint $r=r_{\max}$; §3.3, pp. 23–24, for the conditional Laplace estimate.
