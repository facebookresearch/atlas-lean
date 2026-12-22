# Exact generating function of the first gap of a symmetric random walk

Decomposing a continuous symmetric random walk at its almost surely unique maximum expresses the generating function of the first-gap survival probability $\mathbb{P}(d_{1,n} > \delta)$ as the square of a single-sided barrier survival series determined by the Pollaczek–Spitzer formula.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with a continuous symmetric probability density $f(x) = f(-x)$ on $\mathbb{R}$, and let $d_{1,n} = M_{1,n} - M_{2,n}$ be the gap between the global maximum and second maximum of $(S_0, S_1, \dots, S_n)$. For $\delta \ge 0$ and $m \ge 0$, define the single-sided survival probability $h_m(\delta) = \mathbb{P}(S_1 < -\delta, \dots, S_m < -\delta)$ (with $h_0(\delta) = 1$) and its generating function $H(s, \delta) = \sum_{m=0}^{\infty} h_m(\delta) s^m$ ($|s| < 1$).

**Path-decomposition factorization.** For every $n \ge 0$, $\delta \ge 0$, and $|s| < 1$,

$$
\mathbb{P}(d_{1,n} > \delta) = \sum_{k=0}^n h_k(\delta)\,h_{n-k}(\delta), \qquad \sum_{n=0}^{\infty} \mathbb{P}(d_{1,n} > \delta)\,s^n = \bigl(H(s, \delta)\bigr)^2.
$$

**Reduction to the running maximum.** For every $\delta \ge 0$ and $|s| < 1$,

$$
H(s, \delta) = 1 + s \int_{\delta}^{\infty} f(x) \left(\sum_{m=0}^{\infty} s^m \,\mathbb{P}(M_m < x - \delta)\right) dx,
$$

where the inner generating function is fixed by the Pollaczek–Spitzer formula via Laplace inversion in $y = x - \delta$.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)

## Proof depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)
- [Strong Markov property for i.i.d. sequences: the post-stopping-time sequence is i.i.d](../../../strong-markov-property-of-i-i-d-sequences/strong-markov-iid-post-stopping-time-seq.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013), 070601, [APS](https://doi.org/10.1103/PhysRevLett.111.070601).
- G. Schehr and S. N. Majumdar, *Exact record and order statistics of random walks via first-passage ideas*, in *First-Passage Phenomena and Their Applications* (R. Metzler, G. Oshanin, S. Redner, eds.), World Scientific (2014), Chapter 10, [World Scientific](https://doi.org/10.1142/9789814590297_0010).
