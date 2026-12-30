# Williams's characterisation of Itô's Brownian excursion measure

Itô's Brownian excursion measure is obtained by choosing the signed extreme value $x$ of the excursion according to $\frac12 x^{-2}\,dx$ on $\mathbb R \setminus \{0\}$ and then, for $x > 0$, running a three-dimensional Bessel process from $0$ up to $x$ followed by $x$ minus an independent three-dimensional Bessel process from $0$ until it reaches $x$ (and the negative of this path for $x < 0$).

Let $n$ be [Itô's excursion measure](ito-excursion-theorem-poisson-point-process.md) of a standard real Brownian motion, on its [excursion space](ito-excursion-point-process.md) $(U, \mathcal U)$, with the local time $L^0$ of the linked pages, for which [Lévy's identity](levy-identity-reflected-brownian-motion-and-local-time.md) holds. Let $U_+ \subseteq U$ be the positive excursions ($e(u) > 0$ for $0 < u < \zeta(e)$) and $U_- \subseteq U$ the negative ones, so that $U = U_+ \cup U_-$. For $e \in U$ let $m(e) = \max_{u \ge 0} e(u)$ if $e \in U_+$ and $m(e) = \min_{u \ge 0} e(u)$ if $e \in U_-$.

On some probability space let $R$ and $\tilde R$ be independent [three-dimensional Bessel processes](three-dimensional-bessel-process.md) started at $0$, and for $x > 0$ let $\tau_x(R) = \inf\{s : R_s > x\}$ and $\tau_x(\tilde R) = \inf\{s : \tilde R_s > x\}$. For $x > 0$ define the process $Z^x$ by

$$
Z^x_t = \begin{cases} R_t & \text{if } 0 \le t \le \tau_x(R), \\ x - \tilde R_{t - \tau_x(R)} & \text{if } \tau_x(R) \le t \le \tau_x(R) + \tau_x(\tilde R), \\ 0 & \text{if } t \ge \tau_x(R) + \tau_x(\tilde R), \end{cases}
$$

for $x < 0$ set $Z^x_t = -Z^{-x}_t$, and let $Q_x(A) = \mathbb P(Z^x \in A)$ for $x \ne 0$ and $A \in \mathcal U$. Then each $Q_x$ is a probability measure on $(U, \mathcal U)$, $x \mapsto Q_x(A)$ is measurable for every $A \in \mathcal U$, and for every $A \in \mathcal U$

$$
n(A) = \frac12 \int_{\mathbb R \setminus \{0\}} x^{-2}\, Q_x(A)\, dx .
$$

In particular, since $m(Z^x) = x$ almost surely for every $x \ne 0$, the image of $n$ under $m$ is the measure $\frac12 x^{-2}\, dx$ on $\mathbb R \setminus \{0\}$. Taking $A \subseteq U_+$, the image of $n$ restricted to $U_+$ under $m$ has density $\frac{1}{2x^2}$ on $(0, \infty)$.

## Depends on

- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Lévy's identity for reflected Brownian motion and local time](levy-identity-reflected-brownian-motion-and-local-time.md)

## Proof depends on

- [Law of the Brownian excursions that reach a given height](law-of-brownian-excursions-reaching-a-given-height.md)
- [Williams's decomposition of Brownian motion killed at zero](williams-decomposition-of-brownian-motion-killed-at-zero.md)
- [Itô measure of Brownian excursions whose height exceeds $x$](ito-excursion-measure-of-excursions-reaching-height-x.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Strong Markov property of the three-dimensional Bessel process](strong-markov-property-of-the-three-dimensional-bessel-process.md)
- [The three-dimensional Bessel diffusion with entrance at zero](three-dimensional-bessel-diffusion-with-entrance-at-zero.md)

## Remarks

The source's claims beyond the statement above. The second source recalls two descriptions of Itô's law $\Lambda$ for the excursions away from $0$ of reflecting Brownian motion (Section 1, Descriptions I and II): choose a lifetime $t$ according to $(2\pi)^{-1/2} t^{-3/2}\, dt$ on $(0, \infty)$ and then run a three-dimensional Bessel bridge from $0$ to $0$ over time $t$; or choose a maximum $m$ according to $m^{-2}\, dm$ on $(0, \infty)$ and then join back to back two independent three-dimensional Bessel processes started at $0$ and run until they first hit $m$. It attributes the second description to the third source and its proof to the first, and proves the analogue of both descriptions for Bessel processes of every dimension $\delta > 0$ (Theorem 1 and equation (16)).

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, the kernel defined on p. 233 and Theorem 3.1 with equation (12) (p. 234), proved on pp. 234–240.
- J. Pitman and M. Yor, *Decomposition at the maximum for excursions and bridges of one-dimensional diffusions*, in *Itô's Stochastic Calculus and Probability Theory* (N. Ikeda, S. Watanabe, M. Fukushima and H. Kunita, eds.), Springer (1996), 293–310, Section 1 (Descriptions I and II, Theorem 1) and Section 2.2 (equation (16)), authors' copy: [PDF](https://www.stat.berkeley.edu/~pitman/agreement.pdf).
- D. Williams, *Diffusions, Markov Processes, and Martingales, Vol. 1: Foundations*, Wiley (1979), Section II.67 (not read; unverified).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 4, Theorem 4.5 (p. 499) (not read; unverified).
- D. Williams, *Path decomposition and continuity of local time for one-dimensional diffusions I*, Proc. London Math. Soc. (3) 28 (1974), 738–768 (not read; unverified).
