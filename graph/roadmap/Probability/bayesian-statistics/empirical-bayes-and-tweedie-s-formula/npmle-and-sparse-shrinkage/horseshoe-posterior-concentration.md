# Horseshoe posterior concentration around nearly black vectors

The horseshoe prior with global scale of order a fixed power $\alpha\ge1$ of the sparsity level $p_n/n$ achieves minimax-rate risk for its posterior mean and posterior contraction around nearly black vectors.

**Theorem (van der Pas–Kleijn–van der Vaart).** Let $Y\sim N_n(\theta_0,\sigma^2I_n)$ with known $\sigma>0$, let $\ell_0[p_n]=\{\theta\in\mathbb{R}^n:\#\{i:\theta_i\ne0\}\le p_n\}$, and give $\theta$ the horseshoe prior with global parameter $\tau$: independently $\theta_i\mid\lambda_i\sim N(0,\sigma^2\lambda_i^2\tau^2)$, $\lambda_i\sim C^+(0,1)$. Let $T_\tau(Y)=E[\theta\mid Y]$. As $n,p_n\to\infty$ with $p_n=o(n)$ and $\tau\to0$,

$$
\sup_{\theta_0\in\ell_0[p_n]}E_{\theta_0}\|T_\tau(Y)-\theta_0\|^2\lesssim p_n\log\frac1\tau+(n-p_n)\tau\sqrt{\log\frac1\tau},\qquad \sup_{\theta_0\in\ell_0[p_n]}E_{\theta_0}\sum_{i=1}^n\mathrm{Var}(\theta_i\mid Y)\lesssim p_n\log\frac1\tau+(n-p_n)\tau\sqrt{\log\frac1\tau}.
$$

Consequently, for $\tau=(p_n/n)^\alpha$ with $\alpha\ge1$ and every $M_n\to\infty$,

$$
\sup_{\theta_0\in\ell_0[p_n]}E_{\theta_0}\Pi_\tau\Bigl(\theta:\|\theta-\theta_0\|^2>M_np_n\log\frac n{p_n}\ \Big|\ Y\Bigr)\to0,
$$

and the same holds with $\theta_0$ replaced by $T_\tau(Y)$ inside the probability.

These are upper bounds; the posterior cannot contract around the truth faster than the minimax rate $p_n\log(n/p_n)$ uniformly over the sparse class, but the spread of the posterior around $T_\tau(Y)$ can be smaller for some truths and choices of $\tau$. The source shows that $\tau\asymp(p_n/n)\sqrt{\log(n/p_n)}$ gives spread of the right order for truths with large nonzero coordinates.

## Expansion

Express the posterior mean coordinatewise as $Y_i$ times the posterior mean of the shrinkage factor $1-\kappa_i$, $\kappa_i=1/(1+\lambda_i^2\tau^2)$, and derive two-sided bounds on it via integrals against the half-Cauchy density. Bound the risk separately on zero coordinates (strong shrinkage for $|Y_i|$ below about $\sigma\sqrt{2\log(1/\tau)}$) and nonzero coordinates (bounded bias). Obtain the contraction statement from the risk bound and a bound on the posterior variance by Markov's inequality.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. L. van der Pas, B. J. K. Kleijn and A. W. van der Vaart, *The horseshoe estimator: posterior concentration around nearly black vectors*, Electronic Journal of Statistics 8(2) (2014), 2585–2618, Section 3, <https://doi.org/10.1214/14-EJS962>.
