# Martingale central limit theorem for bounded increments

Let $(M_n)_{n\ge 0}$ be a real martingale on a probability space with filtration $(\mathcal F_n)$ and $M_0=0$ almost surely. Write $\xi_k=M_k-M_{k-1}$ and assume that $|\xi_k|\le c$ almost surely for every $k\ge 1$, for one finite constant $c\ge 0$. If the normalized predictable quadratic variation

$$
V_n=\frac{1}{n}\sum_{k=1}^n \mathbb E[\xi_k^2\mid\mathcal F_{k-1}]
$$

converges in probability to a constant $\sigma^2\ge 0$, then $M_n/\sqrt n$ converges in distribution to $\mathcal N(0,\sigma^2)$. Here $\mathcal N(0,0)$ denotes the point mass at zero.

For $\sigma>0$, use the triangular array with row $n$ given by $X_{n,k}=\xi_k/(\sigma\sqrt n)$, $1\le k\le n$. Its partial sums are $M_k/(\sigma\sqrt n)$, square-integrable martingales for the original filtration. Its predictable quadratic variation at the end of the row is $V_n/\sigma^2$, which converges in probability to one. Its deterministic increment bound $c/(\sigma\sqrt n)$ tends to zero, so it satisfies conditional Lindeberg. The array CLT gives convergence to the standard normal law; multiplying by $\sigma$ gives the stated limit. When $\sigma^2=0$, the separate second-moment argument gives convergence in $L^2$, hence in distribution.

In both cases weak convergence gives the characteristic-function limit: apply it to the bounded continuous functions $\cos(ux)$ and $\sin(ux)$, for each $u\in\mathbb R$, to obtain

$$
\mathbb E\left[\exp\!\left(iu\frac{M_n}{\sqrt n}\right)\right] \longrightarrow \exp(-\sigma^2u^2/2).
$$

## Depends on

- [Martingale](../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Predictable quadratic variation](../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)

## Proof depends on

- [Martingale CLT under the conditional-variance normalization](martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)
- [Uniformly small row increments imply conditional Lindeberg](uniformly-small-row-increments-imply-lindeberg.md)
- [Zero predictable-variance limit implies $L^2$ convergence](bounded-martingale-normalized-second-moment-at-zero-variance.md)

## Sources

- Péter Major, [*Central limit theorems for martingales*](https://static.renyi.hu/~major/probability/martingale.pdf), p. 3, central limit theorem for triangular arrays of martingale differences, conditions (1.2) and (1.3).
- Rick Durrett, [*Probability: Theory and Examples*](https://math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed. (2019), §4.5, pp. 240–241, for the expectation identity used when $\sigma^2=0$.
- P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 35 (martingale background).
- P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press, 1980, Chapter 3 (central limit theory for martingales).
