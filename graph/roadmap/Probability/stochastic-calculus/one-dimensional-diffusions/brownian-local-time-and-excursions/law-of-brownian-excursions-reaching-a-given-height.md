# Law of the Brownian excursions that reach a given height

Normalised to a probability, Itô's excursion measure restricted to the excursions reaching height $a > 0$ is the law of a Brownian path run from its last zero before first hitting $a$, followed by an independent Brownian motion started at $a$ and stopped at $0$.

Let $n$ be [Itô's excursion measure](ito-excursion-theorem-poisson-point-process.md) on the [excursion space](ito-excursion-point-process.md) $(U, \mathcal U)$ of a standard real Brownian motion. Fix $a > 0$ and let

$$
U_a = \Bigl\{e \in U : e(u) > 0 \text{ for } 0 < u < \zeta(e), \ \sup_{u \ge 0} e(u) \ge a\Bigr\}
$$

be the set of positive excursions whose maximum is at least $a$. On some probability space let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ and, independent of it, let $(\tilde B_t)_{t \ge 0}$ be a real Brownian motion started at $a$ and stopped when it first hits $0$. Let $\tau = \inf\{u \ge 0 : B_u = a\}$, let $\eta = \sup\{t < \tau : B_t = 0\}$, and define

$$
Z_t = \begin{cases} B_{\eta + t} & \text{if } 0 \le t \le \tau - \eta, \\ \tilde B_{t - \tau + \eta} & \text{if } t \ge \tau - \eta. \end{cases}
$$

Then $Z$ is a random element of $U$, and its law is the restriction of $n$ to $U_a$ normalised to be a probability measure: $\mathbb P(Z \in A) = n(A \cap U_a) / n(U_a)$ for every $A \in \mathcal U$, where $0 < n(U_a) < \infty$.

## Depends on

- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Poisson random measure with σ-finite intensity](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Itô measure of Brownian excursions whose height exceeds $x$](ito-excursion-measure-of-excursions-reaching-height-x.md)
- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Proposition 3.3 (p. 237).
