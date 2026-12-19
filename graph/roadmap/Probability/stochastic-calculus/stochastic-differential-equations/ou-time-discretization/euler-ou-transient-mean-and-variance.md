# Finite-step Euler mean and variance for OU

From a deterministic start, the Euler–Maruyama scheme for the scalar Ornstein–Uhlenbeck equation has an exactly Gaussian law at every step $n \ge 0$. This page gives its mean and variance and compares them with the [exact transient moments](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md) at the grid times $t_n = nh$.

## Setting

Let $W$ be a standard Brownian motion on a probability space, let $\theta > 0$, let $\sigma$ and $y$ be real, and let $h \ge 0$. Let $X$ be the [pathwise solution](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md) of $dX_t = -\theta X_t\,dt + \sigma\,dW_t$ with $X_0 = y$. The [Euler–Maruyama scheme](euler-maruyama-scheme-for-ou.md) is

$$Y_0 = y, \qquad Y_{k+1} = Y_k - \theta h\,Y_k + \sigma\bigl(W_{(k+1)h} - W_{kh}\bigr), \qquad k \ge 0 .$$

Put $a = 1 - \theta h$ and

$$m_n = a^n y, \qquad v_n = \sigma^2 h \sum_{j=0}^{n-1} a^{2j}, \qquad \mu_n = e^{-\theta nh}\,y, \qquad s_n = \frac{\sigma^2\bigl(1 - e^{-2\theta nh}\bigr)}{2\theta},$$

and write $\mathcal N(m, 0)$ for the point mass at $m$.

## Theorem

1. For every $n \ge 0$, $Y_n$ has the Gaussian law $\mathcal N(m_n, v_n)$ and $X_{nh}$ has the Gaussian law $\mathcal N(\mu_n, s_n)$.
2. $e^{-\theta nh} = (e^{-\theta h})^n$, so $\mu_n = (e^{-\theta h})^n y$ while $m_n = (1 - \theta h)^n y$, where $1 - \theta h = \sum_{k < 2} (-\theta h)^k/k!$ is the first-order truncation of the exponential series of $e^{-\theta h}$; and $\bigl|e^{-\theta h} - (1 - \theta h)\bigr| \le (\theta h)^2$ when $\theta h \le 1$.
3. For every $n \ge 0$, the mean and variance errors are

    $$\mathbb E[Y_n] - \mathbb E[X_{nh}] = \bigl((1 - \theta h)^n - e^{-\theta nh}\bigr)\,y, \qquad \operatorname{Var}[Y_n] - \operatorname{Var}[X_{nh}] = v_n - s_n,$$

    and both are $0$ at $n = 0$.

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” *A First Course in Quantitative Economics with Python*, §§39.2.1–39.2.2, equations (39.2)–(39.3)](https://intro.quantecon.org/ar1_processes.html#moving-average-representation). Their finite moving-average expansion, Gaussian law, and variance recursion specialize to $a=1-\theta h$, intercept zero, innovation standard deviation $c=\sigma\sqrt h$, and deterministic $X_0=y$. The deterministic start, the sum for $v_n$, the Brownian increments, the truncation bound and the errors are derived here.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.2, printed p. 81, equations (6.27)–(6.30)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=89), Cambridge University Press, 2019. Their exact conditional law is Gaussian with mean $e^{-\lambda(t-s)}x(s)$ and variance $q(1-e^{-2\lambda(t-s)})/(2\lambda)$. Set $s=0$, $t=nh$, $\lambda=\theta$ and $q=\sigma^2$ for the continuous comparison; it is not the Euler law.
