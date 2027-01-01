# Frequentist coverage of adaptive nonparametric credible sets

In the mildly ill-posed Gaussian sequence model, empirical Bayes credible balls inflated by a constant factor are honest confidence sets over norm-bounded sets of polished-tail parameters, and their radius obeys adaptive minimax-order upper bounds.

**Theorem (Szabó–van der Vaart–van Zanten).** Observe $X_i=\kappa_i\theta_i+n^{-1/2}Z_i$, $i\ge1$, with $Z_i$ i.i.d. $N(0,1)$ and $C^{-2}i^{-2p}\le\kappa_i^2\le C^2i^{-2p}$ for fixed $p\ge0$, $C>0$. Let $0<\gamma<1$ and $A>0$. For $\alpha>0$ let $\Pi_\alpha=\bigotimes_iN(0,i^{-1-2\alpha})$, with posterior mean $\hat\theta_{n,\alpha}$ and radius $r_{n,\gamma}(\alpha)$ defined by $\Pi_\alpha(\|\theta-\hat\theta_{n,\alpha}\|_2\le r_{n,\gamma}(\alpha)\mid X)=1-\gamma$; for $\alpha=0$ define $\hat\theta_{n,0}$ by the same coordinate formula and set $r_{n,\gamma}(0)=\infty$, so that the ball is the whole space. Let $\hat\alpha_n$ maximize the marginal likelihood of $\alpha$ over $[0,A]$ and set $\hat C_n(L)=\{\theta:\|\theta-\hat\theta_{n,\hat\alpha_n}\|_2\le Lr_{n,\gamma}(\hat\alpha_n)\}$. For $L_0>0$, $N_0\ge1$, $\rho\ge2$ let $\Theta_{pt}(L_0)$ be the set of $\theta\in\ell_2$ with

$$
\sum_{i\ge N}\theta_i^2\le L_0\sum_{i=N}^{\rho N}\theta_i^2\qquad\text{for all }N\ge N_0 .
$$

1. (Coverage) For all $A,L_0,N_0$ and fixed $M>0$ there is $L$ with $\inf_{\theta_0\in\Theta_{pt}(L_0),\ \|\theta_0\|_2\le M}P_{\theta_0}\bigl(\theta_0\in\hat C_n(L)\bigr)\to1$.
2. (Size) For every $\beta\in(0,A]$ and $M>0$ there is $K$ with

$$
\inf_{\theta_0\in\Theta^\beta(M)}P_{\theta_0}\Bigl(r_{n,\gamma}(\hat\alpha_n)\le KM^{(1/2+p)/(1+2\beta+2p)}n^{-\beta/(1+2\beta+2p)}\Bigr)\to1,
$$

where $\Theta^\beta(M)=\{\theta:\sup_ii^{1+2\beta}\theta_i^2\le M\}$ is the hyperrectangle of order $\beta$, for which $n^{-\beta/(1+2\beta+2p)}$ is the minimax rate.

The size statement is an upper bound uniform over each regularity class; the zero sequence lies in every class, so matching class-specific lower bounds cannot hold simultaneously over different smoothness classes. Self-similar parameters, a subclass of polished-tail parameters, satisfy a matching oracle bound in the source.

## Expansion

Write the posterior under $\Pi_\alpha$ coordinatewise and the marginal log-likelihood of $\alpha$ explicitly. Prove that, uniformly over polished-tail parameters, $\hat\alpha_n$ lies with probability tending to one between two deterministic bounds $\underline\alpha_n(\theta_0)\le\overline\alpha_n(\theta_0)$ obtained from the bias–variance balance of the marginal likelihood. Deduce coverage from lower bounds on $r_{n,\gamma}(\alpha)$ and upper bounds on $\|\hat\theta_{n,\alpha}-\theta_0\|_2$ over $\alpha$ in that range, and the size bound from monotonicity of $r_{n,\gamma}$ in $\alpha$ and a lower bound on $\hat\alpha_n$ over hyperrectangles.

## Depends on

- [Freedman's failure of the Bernstein-von Mises theorem in infinite dimensions](../foundations-and-posterior-asymptotics/freedman-failure-of-infinite-dimensional-bvm.md)

## Proof depends on

- [Freedman's failure of the Bernstein-von Mises theorem in infinite dimensions](../foundations-and-posterior-asymptotics/freedman-failure-of-infinite-dimensional-bvm.md)
- [Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors](gaussian-process-prior-contraction-rates.md)

## Sources

- B. Szabó, A. W. van der Vaart and J. H. van Zanten, *Frequentist coverage of adaptive nonparametric Bayesian credible sets*, Annals of Statistics 43(4) (2015), 1391–1428, Theorem 3.6 and Proposition 3.8, <https://doi.org/10.1214/14-AOS1270>.
