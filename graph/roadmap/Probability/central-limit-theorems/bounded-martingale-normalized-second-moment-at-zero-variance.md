# Zero predictable-variance limit implies $L^2$ convergence for bounded martingale increments

Let $(M_n)_{n\ge 0}$ be a real martingale on a probability space with filtration $(\mathcal F_n)$ and $M_0=0$ almost surely. Write $\xi_k=M_k-M_{k-1}$ and assume $|\xi_k|\le c$ almost surely for every $k\ge 1$, for one finite constant $c\ge 0$. If

$$
V_n=\frac{1}{n}\sum_{k=1}^n \mathbb E[\xi_k^2\mid\mathcal F_{k-1}]
$$

converges to zero in probability, then $M_n/\sqrt n\to 0$ in $L^2$.

Bounded increments make each $M_n$ square-integrable and give $0\le V_n\le c^2$ almost surely. The expectation identity for predictable quadratic variation gives $\mathbb E[(M_n/\sqrt n)^2]=\mathbb E[V_n]$. For each $\varepsilon>0$,

$$
0\le\mathbb E[V_n]\le \varepsilon+c^2\mathbb P(V_n>\varepsilon).
$$

Taking the limit superior and then letting $\varepsilon$ decrease to zero proves the assertion. In particular, the limiting law is a point mass; it is not necessary to divide by the limiting standard deviation.

## Depends on

- [Martingale](../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Predictable quadratic variation](../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)

## Proof depends on

- [Expectation of the predictable quadratic variation](../martingales/doob-s-maximal-inequalities/integral-predictable-quadratic-variation.md)

## Sources

- Rick Durrett, [*Probability: Theory and Examples*](https://math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed. (2019), §4.5, pp. 240–241, for the second-moment identity with the predictable increasing process. The remaining bound follows by splitting at $\varepsilon$ as above.
