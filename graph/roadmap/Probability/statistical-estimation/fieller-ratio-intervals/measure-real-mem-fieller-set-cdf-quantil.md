# Exact level of Fieller's set

Let $\mu$ be a probability measure on a measurable space
$\Omega$, and let the pair of estimates $(\hat\beta_Y, \hat\beta_X) : \Omega \to \mathbb R^2$ have
a Gaussian law under $\mu$, with means $\beta_Y$ and $\beta_X \ne 0$,
$\operatorname{Var}\hat\beta_Y = v_{YY}$, $\operatorname{Var}\hat\beta_X = v_{XX}$ and
$\operatorname{Cov}(\hat\beta_Y, \hat\beta_X) = v_{XY}$. Let
$V(t) = v_{YY} - 2t v_{XY} + t^2 v_{XX}$ for real $t$, let $\theta = \beta_Y / \beta_X$ with
$V(\theta) > 0$, let $0 < \alpha < 1$, and let $z = z_{1-\alpha/2}$ be the
$(1 - \alpha/2)$-quantile of the standard normal law (`cdfQuantile`). Then:

1. for every real $t$, the statistic $\hat\beta_Y - t\hat\beta_X$ has mean $\beta_Y - t\beta_X$;
2. for every outcome and every real $t$ with $V(t) > 0$, Fieller's set
   $\{\theta' : (\hat\beta_Y - \theta'\hat\beta_X)^2 \le z^2 V(\theta')\}$ contains $t$ if and
   only if $|\hat\beta_Y - t\hat\beta_X| / \sqrt{V(t)} \le z$;
3. Fieller's set contains $\theta$ with probability exactly $1 - \alpha$.

## Sources

- S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26 (2017), 2333–2355, §3.4.2, which takes the two estimates to be normally distributed and computes confidence intervals for the ratio by Fieller's theorem. The level $1 - \alpha$ is derived here.
