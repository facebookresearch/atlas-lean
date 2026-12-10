# Zero counts are at least as likely as under the Poisson law

A count law is either the
Poisson law or the negative binomial law with shape $\theta$ (valid when $\theta > 0$); at mean
$\mu \ge 0$ it has mass function $p_\mu(k)$, Poisson $e^{-\mu}\mu^k/k!$ or negative binomial
$\frac{\theta^{(k)}}{k!}(\frac{\theta}{\theta + \mu})^\theta(\frac{\mu}{\theta + \mu})^k$, where
$\theta^{(k)} = \theta(\theta + 1)\cdots(\theta + k - 1)$. For a valid law and $\mu \ge 0$,
$p_\mu(0) \ge e^{-\mu}$. For the Poisson law this is an equality; see `CountLaw.pmf_poisson_zero`.
