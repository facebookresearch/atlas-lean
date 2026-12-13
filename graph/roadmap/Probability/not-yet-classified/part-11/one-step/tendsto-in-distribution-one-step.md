# One-step estimator asymptotic normality

Let $E$ be a finite-dimensional real inner product space with its Borel $\sigma$-algebra, $(\mathcal X,\nu)$ a measure space, $p:E\times\mathcal X\to\mathbb R$ arbitrary and $\theta_0\in E$. Put $P_{\theta_0}=\operatorname{withDensity}(\nu,x\mapsto\operatorname{ofReal}(p(\theta_0,x)))$, where $\operatorname{ofReal}$ takes the nonnegative part as an extended nonnegative real. Let $X_0,X_1,\ldots$ be mutually independent on a probability space $(\Omega,P)$, each almost everywhere measurable with law $P_{\theta_0}$.

Write $s(\theta,x)$ for the gradient of $\theta\mapsto\log p(\theta,x)$ at $\theta$. The real logarithm is $\log|u|$ for $u\ne 0$ and $0$ at $u=0$; the gradient is $0$ at points of nondifferentiability. Assume the score is jointly measurable and that $s(\theta_0,\cdot)$ is measurable, square-integrable and has mean zero under $P_{\theta_0}$. Define the Fisher information operator by

$$Jt=\int_{\mathcal X}\langle s(\theta_0,x),t\rangle s(\theta_0,x)\,dP_{\theta_0}(x).$$

Assume $J$ is invertible. Suppose there are $\delta>0$ and a measurable real function $M$ integrable under $P_{\theta_0}$ such that, for every $x$, the score is differentiable in $\theta$ on the open ball $B(\theta_0,\delta)$ and, for every $\theta$ in that ball,

$$\|D_\theta s(\theta,x)-D_\theta s(\theta_0,x)\|\le M(x)\|\theta-\theta_0\|.$$

Set $H(x)=D_\theta s(\theta_0,x)$. Assume $n^{-1}\sum_{i<n}H(X_i)$ converges in probability to $\int H\,dP_{\theta_0}=-J$, using the total Bochner integral. Let $Y$ be a map into $E$ on a possibly different probability space $(\Omega',P')$. For every $t\in E$, assume that $\langle Y,t\rangle$ is almost everywhere measurable under $P'$ and has law $\mathcal N(0,\langle Jt,t\rangle)$, with the point mass at zero in the zero-variance case. These projection laws imply that $Y$ is almost everywhere measurable under $P'$ by reconstruction in a finite orthonormal basis; no separate measurability assumption on $Y$ is needed.

If each starter $\tilde\theta_n$ is almost everywhere measurable under $P$ and $\sqrt n(\tilde\theta_n-\theta_0)$ is bounded in probability, then as $n\to\infty$,

$$\sqrt{n}\Big(\tilde\theta_n + J^{-1} \frac{1}{n} \sum_{i < n} s(\tilde\theta_n, X_i) - \theta_0\Big) \Rightarrow J^{-1} Y.$$

The scaled averages use the convention $0^{-1}=0$ at $n=0$.

## Sources

- For one-step estimation background: A. W. van der Vaart, *Asymptotic Statistics* (1998), §5.7.
