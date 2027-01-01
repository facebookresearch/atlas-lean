# Finite-dimensional limits of centered stable partial sums

Let $(\xi_j)_{j\ge 1}$ be independent identically distributed real random variables. Fix $0<\alpha<2$, and let $a_n>0$ and $b_n\in\mathbb R$ be deterministic sequences. Suppose the laws of

$$
S_{n,n}=\frac{1}{a_n}\left(\sum_{j=1}^n\xi_j-b_n\right)
$$

converge weakly to a nondegenerate $\alpha$-stable law $\mu$. For integers $k\ge 0$ set

$$
S_{n,k}=\frac{1}{a_n}\left(\sum_{j=1}^k\xi_j-\frac{k}{n}b_n\right),\qquad S_{n,0}=0.
$$

Let $X$ be the real $\alpha$-stable Lévy process with $X_1$ of law $\mu$. For every sequence of nonnegative integers $k_n$ with $k_n/n\to u\ge 0$, $S_{n,k_n}$ converges in law to $X_u$, including the point mass at zero when $u=0$. In particular, for each fixed $0=t_0<t_1<\cdots<t_m<\infty$, the vector with coordinates $S_{n,\lfloor nt_i\rfloor}-S_{n,\lfloor nt_{i-1}\rfloor}$ converges in law to the vector with coordinates $X_{t_i}-X_{t_{i-1}}$ for $1\le i\le m$. The limiting increments are independent, and the coordinate for $i$ has the law of $X_{t_i-t_{i-1}}$. Thus the step process $t\mapsto S_{n,\lfloor nt\rfloor}$ has finite-dimensional distributions converging to those of $X$.

## Depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [$\alpha$-stable Lévy processes and self-similarity](alpha-stable-levy-processes-and-scaling.md)

## Proof depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)

## Expansion

Separate the convergence of the normalized continuous logarithms of the row characteristic functions from the block-length limit. Then record how convergence of independent disjoint blocks gives the joint convergence at fixed times.

## Sources

- O. Kallenberg, [*Foundations of Modern Probability*](https://www.cmat.edu.uy/~mordecki/digital-library/Kallenberg.Foundations-of-modern-Probability-1997.pdf), 1st ed., Springer (1997), proof of Corollary 13.16 (pp. 246–247), for convergence of normalized characteristic logarithms, and the first step of the proof of Theorem 14.14 (pp. 263–264), for finite-dimensional convergence of the row-wise random walks.
