# $J_1$ tightness of centered stable partial-sum paths

Let $(\xi_j)_{j\ge 1}$ be independent identically distributed real random variables. Fix $0<\alpha<2$, and let $a_n>0$ and $b_n\in\mathbb R$ be deterministic sequences. Suppose $a_n^{-1}(\sum_{j=1}^n\xi_j-b_n)$ converges in law to a nondegenerate $\alpha$-stable law. For $t\ge 0$ define the right-continuous step process

$$
Y_n(t)=\frac{1}{a_n}\left(\sum_{j=1}^{\lfloor nt\rfloor}\xi_j-\frac{\lfloor nt\rfloor}{n}b_n\right),
$$

with the empty sum equal to zero. The laws of $Y_n$ are tight in the space $D([0,\infty),\mathbb R)$ of càdlàg paths with the local Skorokhod $J_1$ topology. Moreover, for any stopping times $\tau_n$ for the natural filtrations of the respective $Y_n$, bounded by a common finite constant, and any deterministic $h_n>0$ with $h_n\to 0$, the increments $Y_n(\tau_n+h_n)-Y_n(\tau_n)$ tend to zero in probability.

In the local $J_1$ topology, convergence is equivalent to $J_1$ convergence of the restrictions on every finite interval $[0,T]$ for which the limiting path is continuous at $T$.

## Depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Skorokhod space $D([0,T],E)$ for a metric space $E$](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Finite-dimensional limits of centered stable partial sums](stable-limit-finite-dimensional-marginals.md), in particular the block limit for a vanishing proportion of a row.

- [Aldous tightness criterion on a bounded interval](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md), for the stopping-time increment condition. Here the criterion is used in its half-line form.

## Expansion

Separate the stopped increment estimate for the sampling grid from the half-line form of Aldous’s criterion. State which coordinate tightness and modulus conditions give relative compactness in the local topology, as in Theorem A2.2.

## Sources

- O. Kallenberg, [*Foundations of Modern Probability*](https://www.cmat.edu.uy/~mordecki/digital-library/Kallenberg.Foundations-of-modern-Probability-1997.pdf), 1st ed., Springer (1997), Theorem 14.10 (pp. 261–262), Theorem 14.11 (p. 262), the proof of Theorem 14.14 (pp. 263–264), and Appendix A2, Theorem A2.2 (p. 458). The stopping-time bound is the one verified in the proof of Theorem 14.14.
