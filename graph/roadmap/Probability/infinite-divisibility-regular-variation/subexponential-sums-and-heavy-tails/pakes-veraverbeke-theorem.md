# Pakes-Veraverbeke theorem

For a random walk with negative drift whose integrated tail is subexponential, the tail of the overall maximum is asymptotic to the integrated tail divided by the drift.

**Theorem (Pakes; Veraverbeke).** Let $S_0=0$ and $S_n=\xi_1+\dots+\xi_n$, where $\xi_1,\xi_2,\dots$ are independent with common distribution function $F$ and finite mean $E\xi_1=-a<0$. Let $M=\sup_{n\ge0}S_n$ (finite almost surely) and let $F_I$ be the integrated-tail distribution function given by

$$
1-F_I(x)=\min\Big(1,\int_x^\infty\big(1-F(y)\big)\,dy\Big),\qquad x\ge0 .
$$

If $F_I$ is subexponential, i.e. $\overline{F_I*F_I}(x)\sim2\,\overline{F_I}(x)$ as $x\to\infty$, then

$$
P(M>x)\sim\frac{1}{a}\int_x^\infty\big(1-F(y)\big)\,dy\qquad(x\to\infty).
$$

## Expansion

The proof uses the ladder-height decomposition: $M$ is a geometric sum of independent ascending ladder heights, and the ladder-height distribution has a tail asymptotic to a constant times $\overline{F_I}$ (via the Wiener-Hopf factorization). Kesten's bound for subexponential convolution powers then allows summing the geometric series term by term, giving $P(M>x)\sim\frac{p}{1-p}\cdot$ ladder tail, which simplifies to $\overline{F_I}(x)/a$. Pages needed: subexponential distributions, Kesten's bound, the geometric-sum lemma and the ladder-height tail asymptotic.

## Depends on

- [Convolution-equivalent distributions](../convolution-equivalent-distributions.md)

## Proof depends on

- [Convolution-equivalent distributions](../convolution-equivalent-distributions.md)
- [Wiener–Hopf factorization for real Lévy processes](../levy-processes-and-functional-limits/wiener-hopf-factorization-for-real-levy-processes.md)

## Sources

- A. G. Pakes, On the tails of waiting-time distributions, Journal of Applied Probability 12(3) (1975), 555-564, main theorem, <https://doi.org/10.1017/s0021900200048361>
- N. Veraverbeke, Asymptotic behaviour of Wiener-Hopf factors of a random walk, Stochastic Processes and their Applications 5(1) (1977), 27-37, main theorem, <https://doi.org/10.1016/0304-4149(77)90047-3>
- S. Foss, D. Korshunov and S. Zachary, An Introduction to Heavy-Tailed and Subexponential Distributions, 2nd ed., Springer (2013), Chapter 5 (Maximum of Random Walk), <https://doi.org/10.1007/978-1-4614-7101-1>
