# Clarke-Barron asymptotics of the relative entropy of Bayes mixtures

For the exponential families and compactly supported priors below, at an interior point of the support where the prior density is positive, the relative entropy between the product law of n observations and the Bayes mixture grows like half the dimension times log n, with an explicit constant involving the Fisher information and the prior density.

**Theorem (Clarke–Barron; exponential-family case).** Let $p_\theta(x)=\exp(\theta\cdot T(x)-M(\theta))$, $\theta\in\Theta$, be a minimal natural exponential family on $\mathbb{R}^d$ with respect to a $\sigma$-finite measure, with $\Theta$ open, so that $I(\theta)=\nabla^2M(\theta)$ is positive definite. Let $w$ be a prior density, continuous on its support, which is a compact set $K\subset\Theta$, and let $\theta$ be an interior point of $K$ with $w(\theta)>0$. Let $M_n(x^n)=\int_K\prod_{i=1}^np_{\theta'}(x_i)\,w(\theta')\,d\theta'$. Then, as $n\to\infty$,

$$
D\bigl(P_\theta^n\,\|\,M_n\bigr)=E_\theta\log\frac{\prod_ip_\theta(X_i)}{M_n(X^n)}=\frac d2\log\frac{n}{2\pi e}+\frac12\log\det I(\theta)+\log\frac1{w(\theta)}+o(1),
$$

and the $o(1)$ is uniform over $\theta$ in compact subsets of the interior of $K$ on which $w$ is bounded below by a positive constant.

Clarke and Barron prove the expansion for general smooth parametric families under conditions of local differentiability of the log-likelihood, integrability of its local second-derivative envelope, and posterior consistency; in the exponential-family setting with a compactly supported prior these hold, and that is the case stated here. The expansion identifies the redundancy of Bayes mixture codes and the cumulative predictive log-loss regret of the Bayes predictive densities, not the risk of a single next-step prediction.

## Expansion

Write $\log(\prod_ip_\theta(X_i)/M_n)=-\log\int_K\exp\{n[(\theta'-\theta)\cdot\bar T_n-(M(\theta')-M(\theta))]\}w(\theta')d\theta'$ with $\bar T_n=n^{-1}\sum_iT(X_i)$. On the event that $\bar T_n$ is close to $\nabla M(\theta)$, apply Laplace's method around the maximizer $\hat\theta_n$ of the exponent, which lies in the interior of $K$ with high probability, to get $\frac d2\log\frac n{2\pi}+\frac12\log\det I(\hat\theta_n)-\log w(\hat\theta_n)-\frac n2(\hat\theta_n-\theta)^\top I(\theta)(\hat\theta_n-\theta)+o_P(1)$. Take expectations using that $n(\hat\theta_n-\theta)^\top I(\theta)(\hat\theta_n-\theta)$ has mean $d+o(1)$, and control the complementary event and uniform integrability by the boundedness of $K$ and exponential moments of $T$ under $p_\theta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. S. Clarke and A. R. Barron, *Information-theoretic asymptotics of Bayes methods*, IEEE Transactions on Information Theory 36(3) (1990), 453–471, <https://doi.org/10.1109/18.54897>.
