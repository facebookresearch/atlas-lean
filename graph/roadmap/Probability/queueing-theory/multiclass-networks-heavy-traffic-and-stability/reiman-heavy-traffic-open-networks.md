# Reiman's heavy-traffic limit for open queueing networks

In heavy traffic, the diffusion-scaled queue lengths of a generalized Jackson network converge to a reflected Brownian motion in the orthant.

**Theorem (Reiman).** Fix $d\ge1$, a substochastic routing matrix $P$ on $\{1,\dots,d\}$ with spectral radius less than one, a nonempty set $\mathcal A\subseteq\{1,\dots,d\}$ of stations receiving exogenous arrivals, and the following primitive sequences, all mutually independent, each consisting of i.i.d. variables with finite variance. For each station $i\in\mathcal A$: exogenous interarrival variables $(u_{i,k})_{k\ge1}$, positive, with mean $1$ and squared coefficient of variation $c_{a,i}^2$; stations $i\notin\mathcal A$ have no exogenous stream, and $\alpha^n_i=0$ for them. For every station $i\in\{1,\dots,d\}$: service variables $(v_{i,k})_{k\ge1}$, positive, with mean $1$ and squared coefficient of variation $c_{s,i}^2$, and routing vectors $(\phi_{i,k})_{k\ge1}$ with $\Pr(\phi_{i,k}=e_j)=P_{ij}$ and $\Pr(\phi_{i,k}=0)=1-\sum_jP_{ij}$. Each station has a single server that is work-conserving (never idle while customers are present) and serves its queue in first-come-first-served order. In the $n$-th network, initially empty, exogenous interarrival times at station $i\in\mathcal A$ are $u_{i,k}/\alpha^n_i$ with $\alpha^n_i>0$, and service times at station $i$ are $v_{i,k}/\mu^n_i$. Let $R=I-P^\top$ and $\lambda^n=R^{-1}\alpha^n$, and assume $\alpha^n\to\alpha$, $\mu^n\to\mu$ with $\mu_i>0$, and $\sqrt n(\lambda^n-\mu^n)\to\theta\in\mathbb R^d$. Let $Q^n(t)$ be the queue-length vector. Then $(Q^n(nt)/\sqrt n)_{t\ge0}$ converges in distribution in $D([0,\infty);\mathbb R^d)$ to the reflected Brownian motion in the orthant with reflection matrix $R$, started at $0$, drift $R\theta$, and covariance matrix $\Gamma$ with entries

$$\Gamma_{kl}=a_k\delta_{kl}+\sum_j\lambda_j\bigl(P_{jk}\delta_{kl}-P_{jk}P_{jl}\bigr)+\sum_j\lambda_jc_{s,j}^2\bigl(P_{jk}-\delta_{jk}\bigr)\bigl(P_{jl}-\delta_{jl}\bigr),$$

where $a_k=\alpha_kc_{a,k}^2$ for $k\in\mathcal A$ and $a_k=0$ for $k\notin\mathcal A$, and $\lambda=R^{-1}\alpha=\mu$.

## Expansion

Write the queue-length vector as Q = X + RY, where the netput X collects exogenous arrivals, routed departures and potential services, and Y is the cumulative unused capacity. Compute the mean of the netput at full capacity, alpha - R mu = R(lambda - mu), which gives the drift R theta on the diffusion scale. Prove a joint functional central limit theorem for the fixed-law primitive processes and the routing sums, compose with their law-of-large-numbers time changes to obtain the covariance Gamma, and apply the Lipschitz continuity of the Harrison-Reiman reflection map.

## Depends on

- [Open Jackson network with single servers](../product-form-networks/open-jackson-network.md)
- [Harrison-Reiman reflected Brownian motion in the orthant](harrison-reiman-reflected-brownian-motion.md)

## Proof depends on

- [Harrison-Reiman reflected Brownian motion in the orthant](harrison-reiman-reflected-brownian-motion.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Iglehart-Whitt heavy-traffic functional central limit theorem](iglehart-whitt-heavy-traffic-fclt.md)

## Sources

- M. I. Reiman, Open queueing networks in heavy traffic, Mathematics of Operations Research 9 (1984), 441-458, <https://doi.org/10.1287/moor.9.3.441>.
