# Itô versus Stratonovich integral of Brownian motion

For a standard Brownian motion $B$, $\int_0^T B_t\,dB_t = \frac{1}{2}B_T^2 - \frac{1}{2}T$, the $L^2$ limit of the left-point sums, while the Fisk–Stratonovich integral is $\int_0^T B_t \circ dB_t = \frac{1}{2}B_T^2$, the limit in probability of the trapezoidal sums.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, fix $T > 0$, and for each integer $n \ge 1$ let $t_k = kT/n$ ($0 \le k \le n$) and $\Delta B_k = B_{t_{k+1}} - B_{t_k}$. Define the left-point Itô approximant and the trapezoidal Stratonovich approximant

$$
I_n^{\mathrm{It\hat{o}}} = \sum_{k=0}^{n-1} B_{t_k}\, \Delta B_k, \qquad I_n^{\mathrm{Strat}} = \sum_{k=0}^{n-1} \frac{B_{t_k} + B_{t_{k+1}}}{2}\, \Delta B_k.
$$

Then $I_n^{\mathrm{It\hat{o}}} \to \int_0^T B_t\, dB_t$ in $L^2(\mathbb{P})$, $I_n^{\mathrm{Strat}} \to \int_0^T B_t \circ dB_t$ in probability, and

$$
\int_0^T B_t\, dB_t = \frac{1}{2}B_T^2 - \frac{1}{2}T, \qquad \int_0^T B_t \circ dB_t = \frac{1}{2}B_T^2,
$$

differing by the Itô correction $\frac{1}{2}\langle B \rangle_T = \frac{1}{2}T$.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Fisk–Stratonovich integral of continuous semimartingales](stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Exact mean and variance of uniform-mesh Brownian quadratic variation](uniform-mesh-brownian-quadratic-variation-moments.md)
- [Fisk–Stratonovich integral of continuous semimartingales](stratonovich-integral-for-continuous-semimartingales.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.2, Example 3.2.10 and Section 3.3.
- P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stochastic Modelling and Applied Probability 21, Springer (2005), [Springer](https://link.springer.com/book/10.1007/978-3-662-10061-5), Chapter II, Section 7 (Fisk–Stratonovich integral).
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Section 4.6 (Proposition 4.8, and the chain rule for $f \in C^3$ with $f(x) = x^2/2$).
