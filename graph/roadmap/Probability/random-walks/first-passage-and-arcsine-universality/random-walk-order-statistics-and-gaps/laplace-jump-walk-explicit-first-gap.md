# Explicit first-gap distribution for symmetric Laplace jumps

For a random walk with symmetric exponential (Laplace) steps $f(x) = \frac{1}{2b}e^{-|x|/b}$, the Pollaczek–Spitzer integral evaluates in closed form, yielding an exact finite-$n$ first-gap law converging to an exponential distribution of rate $2/b$.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with the symmetric Laplace density $f(x) = \frac{1}{2b} e^{-|x|/b}$ ($b > 0$), so $\hat{f}(k) = (1 + b^2 k^2)^{-1}$.

**Closed-form Pollaczek–Spitzer and barrier series.** For every $|s| < 1$ and $\lambda > 0$,

$$
\sum_{n=0}^{\infty} s^n \,\mathbb{E}\bigl[e^{-\lambda M_n}\bigr] = \frac{1}{\sqrt{1 - s}} \cdot \frac{b\lambda + 1}{b\lambda + \sqrt{1 - s}},
$$

and for every $\delta \ge 0$ and $|s| < 1$, the single-sided barrier generating function is $H(s, \delta) = 1 - e^{-\delta / b} + e^{-\delta / b}(1 - s)^{-1/2}$.

**Exact finite-$n$ first-gap survival probability.** For every $n \ge 1$ and every $\delta \ge 0$,

$$
\mathbb{P}(d_{1,n} > \delta) = e^{-2\delta / b} + 2 e^{-\delta / b}\bigl(1 - e^{-\delta / b}\bigr)\binom{2n}{n} 4^{-n}.
$$

**Stationary limit.** As $n \to \infty$, $\mathbb{P}(d_{1,n} > \delta) \to e^{-2\delta / b}$ with $O(n^{-1/2})$ finite-size correction, so $d_1^{\infty} \sim \operatorname{Exp}(2/b)$ with density $p_1(\delta) = \frac{2}{b} e^{-2\delta / b}$ on $(0, \infty)$.

## Depends on

- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)
- [Stationary limit of the first gap for finite-variance symmetric random walks](stationary-limit-of-random-walk-gaps.md)

## Proof depends on

- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)
- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)
- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)

## Sources

- G. Schehr and S. N. Majumdar, *Universal order statistics of random walks*, Phys. Rev. Lett. 108 (2012), 040601, [APS](https://doi.org/10.1103/PhysRevLett.108.040601).
- S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013), 070601, [APS](https://doi.org/10.1103/PhysRevLett.111.070601).
- G. Schehr and S. N. Majumdar, *Exact record and order statistics of random walks via first-passage ideas*, in *First-Passage Phenomena and Their Applications*, World Scientific (2014), Chapter 10, [World Scientific](https://doi.org/10.1142/9789814590297_0010).
