# Central limit theorem for geometrically ergodic reversible Markov chains

Let $(X_i)_{i\ge 0}$ be a Markov chain on a measurable space $(\mathcal X,\mathcal A)$ with transition kernel $P$ and stationary probability measure $\pi$, so that $\int P(x,A)\,\pi(dx)=\pi(A)$ for every $A\in\mathcal A$. Write $P^n(x,\cdot)$ for the $n$-step transition law. Assume that:

- The chain is $\varphi$-irreducible: there is a nonzero $\sigma$-finite measure $\varphi$ on $(\mathcal X,\mathcal A)$ such that for every $A\in\mathcal A$ with $\varphi(A)>0$ and every $x\in\mathcal X$, some integer $n\ge 1$ satisfies $P^n(x,A)>0$.
- The chain is aperiodic: there are no integer $d\ge 2$ and pairwise disjoint measurable sets $A_0,\ldots,A_{d-1}$ of positive $\pi$-measure for which $P(x,A_{(j+1)\bmod d})=1$ for every $0\le j<d$ and every $x\in A_j$.
- The chain is [geometrically ergodic in total variation](geometric-ergodicity-in-total-variation.md) and is reversible with respect to $\pi$: the measure $\pi(dx)P(x,dy)$ on $\mathcal X\times\mathcal X$ is invariant under exchanging $x$ and $y$.

**Theorem.** For every measurable $h:\mathcal X\to\mathbb R$ with $\int h^2\,d\pi<\infty$, set $f=h-\int h\,d\pi$ and $S_n=\sum_{i=1}^n f(X_i)$. There is a finite $\sigma^2\ge 0$ such that $S_n/\sqrt n$ converges in distribution to $N(0,\sigma^2)$ both when $X_0$ has law $\pi$ and when $X_0=x$ for $\pi$-almost every $x$. Here $N(0,0)$ is the point mass at zero. The variance is the same for both conclusions and is given by

$$
\sigma^2=\lim_{n\to\infty}\frac{1}{n}\mathbb E_\pi[S_n^2]=\gamma_0+2\sum_{k=1}^{\infty}\gamma_k,\qquad \gamma_k=\mathbb E_\pi[f(X_0)f(X_k)]\quad(k\ge 0),
$$

where $\mathbb E_\pi$ denotes expectation for the stationary chain and the series converges absolutely. In particular, if $h$ is constant $\pi$-almost everywhere, then $\sigma^2=0$.

## Proof sketch

Write $Pu(x)=\int u(y)P(x,dy)$ for the action of the kernel on functions. Stationarity makes $P$ a contraction on $L^2(\pi)$ and detailed balance makes it self-adjoint. Let $\langle\cdot,\cdot\rangle_\pi$ be the $L^2(\pi)$ inner product and let $\|\cdot\|_p$ denote the $L^p(\pi)$ norm. Let $M$ and $\rho$ be the prefactor and rate from geometric ergodicity. If $u$ is bounded, centered, and supported on $\{M\le j\}$ for a positive integer $j$, the total variation bound for bounded tests gives, for every integer $k\ge 1$,

$$
\|P^k u\|_2^2=\langle u,P^{2k}u\rangle_\pi\le 2j\|u\|_\infty\|u\|_1\rho^{2k}.
$$

Iterating Cauchy–Schwarz in the same inner product gives $\|Pu\|_2\le\|u\|_2^{1-1/m}\|P^m u\|_2^{1/m}$ for $m=2^r$ and positive integers $r$. Letting $r$ tend to infinity gives $\|Pu\|_2\le\rho\|u\|_2$. These test functions are dense in the centered subspace: truncate a centered function in size and to $\{M\le j\}$, then subtract its mean by a constant on that set, whose measure tends to one. Thus the bound holds on all of $L^2_0(\pi)=\{u\in L^2(\pi):\int u\,d\pi=0\}$.

Consequently $g=\sum_{k\ge 0}P^k f$, with $P^0$ the identity, converges in $L^2(\pi)$ and satisfies $g-Pg=f$. In stationarity the total variation convergence implies ergodicity of the path shift: the Markov property and dominated convergence give mixing for events in separated finite blocks, and approximation by finite-coordinate events gives mixing on the path space. The Poisson equation CLT now applies. Also $|\gamma_k|=|\langle f,P^k f\rangle_\pi|\le\rho^k\|f\|_2^2$, so expanding $\mathbb E_\pi[S_n^2]$ and taking the limit yields the absolutely convergent variance formula. The total variation transfer lemma gives the same Gaussian limit from every start at which the transition law converges to $\pi$ in total variation, hence from $\pi$-almost every start.

## Remarks

When $\gamma_0>0$, the integrated autocorrelation time is $1+2\sum_{k\ge 1}\gamma_k/\gamma_0$, and multiplying it by $\gamma_0$ gives $\sigma^2$. Geometric ergodicity alone does not suffice with only a second moment: Theorem 26 gives a nonreversible counterexample, while Theorem 24 gives a CLT under a finite $2+\delta$ moment for some $\delta>0$. For the separate finite-state result, see the [central limit theorem for additive functionals of finite Markov chains](central-limit-theorem-for-finite-markov-chains.md).

## Depends on

- [Geometric ergodicity in total variation](geometric-ergodicity-in-total-variation.md).
- [Detailed balance makes the joint law symmetric](../bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md).
- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md).

## Proof depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), through the bounded-test bound.
- [Detailed balance makes the joint law symmetric](../bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md), to obtain self-adjointness.
- [A square-integrable Poisson equation implies a stationary Markov chain CLT](poisson-equation-stationary-markov-chain-clt.md).
- [Total variation transfer of a stationary Markov chain CLT](total-variation-transfer-of-stationary-markov-chain-clt.md).

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, <https://arxiv.org/pdf/math/0404033v4>: §2, p. 23 (detailed balance); §3.1, Proposition 3(b), proof on p. 29 (bounded tests); §3.2, p. 31 (irreducibility); §3.4, p. 37 (geometric ergodicity); §5, p. 52, equation (19) (stationary variance); §5.2, pp. 53–55, Theorems 24–26 and Proposition 29 (CLTs and starting points); §5.3, pp. 56–57, Theorem 32 and Corollary 33 (Poisson equation proof route).
