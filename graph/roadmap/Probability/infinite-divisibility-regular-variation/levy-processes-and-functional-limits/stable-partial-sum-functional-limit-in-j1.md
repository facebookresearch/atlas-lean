# Stable functional limit for linearly centered partial sums

Let $(\xi_j)_{j\ge 1}$ be independent identically distributed real random variables. Fix $0<\alpha<2$, and deterministic sequences $a_n>0$ and $b_n\in\mathbb R$ such that $a_n^{-1}(\sum_{j=1}^n\xi_j-b_n)$ converges in law to a nondegenerate $\alpha$-stable law $\mu$. With the empty sum equal to zero, define the càdlàg path on $[0,1]$ by

$$
X^{(n)}_t=\frac{1}{a_n}\left(\sum_{j=1}^{\lfloor nt\rfloor}\xi_j-t b_n\right),\qquad 0\le t\le 1.
$$

Then $X^{(n)}$ converges in law in $D([0,1],\mathbb R)$ with the Skorokhod $J_1$ topology to the restriction to $[0,1]$ of the $\alpha$-stable Lévy process $X$ whose time-one law is $\mu$. The same limit holds for the step process with $\lfloor nt\rfloor b_n/n$ in place of $t b_n$. The limiting process has [jumps](jump-activity-of-levy-paths.md); no strict-stability assumption is made at $\alpha=1$ or elsewhere.

## Depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Skorokhod space $D([0,T],\mathbb R)$ with the $J_1$ metric](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-with-j1-metric.md)
- [$\alpha$-stable Lévy processes and self-similarity](alpha-stable-levy-processes-and-scaling.md)

## Proof depends on

- [Finite-dimensional limits of centered stable partial sums](stable-limit-finite-dimensional-marginals.md)
- [$J_1$ tightness of centered stable partial-sum paths](j1-tightness-of-stable-partial-sum-processes.md)

## Expansion

State the half-line convergence criterion that combines local $J_1$ tightness with convergence at fixed continuity times. Separate its use from the deterministic centering comparison and restriction to $[0,1]$ at a path continuous at the right endpoint.

## Sources

- O. Kallenberg, [*Foundations of Modern Probability*](https://www.cmat.edu.uy/~mordecki/digital-library/Kallenberg.Foundations-of-modern-Probability-1997.pdf), 1st ed., Springer (1997), Corollary 13.16 and its proof (pp. 246–247), Theorem 14.10 (pp. 261–262), Theorem 14.14 (pp. 263–264), and Appendix A2, Theorem A2.2 (p. 458).
- M. Tyran-Kamińska, [*Functional limit theorems for linear processes in the domain of attraction of stable laws*](https://doi.org/10.1016/j.spl.2010.02.011), *Statistics & Probability Letters* 80 (2010), 975–981, §1, p. 976, equation (2) and the equivalent scalar limit for independent innovations.
- J. Jacod and A. N. Shiryaev, [*Limit Theorems for Stochastic Processes*](https://link.springer.com/book/10.1007/978-3-662-05265-5), 2nd ed., Springer (2003), Chapter VII, §3, Theorem 3.4 and Corollary 3.6, for the independent-increment setting.
- A. V. Skorokhod, [*Limit theorems for stochastic processes with independent increments*](https://doi.org/10.1137/1102011), *Theory of Probability and Its Applications* 2 (1957), 138–171, for the historical independent-increment approach.
