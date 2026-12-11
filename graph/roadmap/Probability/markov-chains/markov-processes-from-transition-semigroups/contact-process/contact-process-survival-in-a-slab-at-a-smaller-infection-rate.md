# Survival of the contact process in a slab at a smaller infection rate

Fix an integer $d \ge 1$ and an infection rate $\lambda > 0$. Build the contact process on $\mathbb{Z}^d$ from Harris's graphical representation: on each time-line $\{x\} \times [0, \infty)$, $x \in \mathbb{Z}^d$, deaths occur at the points of a Poisson process of intensity $1$, and from each time-line to each of the $2d$ adjacent time-lines, directed infection arrows occur at the points of a Poisson process of intensity $\lambda$, all these processes being independent. A set $A \times \{0\}$ is *joined* to a point $(y, t)$ inside a region $C \subseteq \mathbb{Z}^d \times [0, \infty)$ if some path from a point of $A \times \{0\}$ to $(y, t)$ lies in $C$ and moves up time-lines, crossing no death, and along infection arrows. The contact process $\xi^A$ started from the set $A$ of infected sites is $\xi^A_t = \{y : A \times \{0\} \text{ is joined to } (y, t)\}$; in it, an infected site recovers at rate $1$ and infects each of its nearest neighbours at rate $\lambda$. Write $P_\lambda$ for the law; $\xi^A$ *survives* if $\xi^A_t \ne \emptyset$ for all $t \ge 0$. For an integer $K \ge 1$, the slab $[-K, K]^{d-1} \times \mathbb{Z} \times [0, \infty)$ is the set of $(x, s) \in \mathbb{Z}^d \times [0, \infty)$ with $|x_i| \le K$ for $1 \le i \le d - 1$, and the process $\xi^A$ *survives in the slab* if, for every $t \ge 0$, $A \times \{0\}$ is joined inside the slab to some point $(y, t)$. This is survival of the contact process in the slab with free boundary conditions, in which attempts by a site of the slab to infect a site outside the slab are ignored. When $d = 1$ the slab is all of $\mathbb{Z} \times [0, \infty)$. For $r > 0$, let $D_r = \{z \in \mathbb{Z}^d : |z_i| \le r \text{ for } 1 \le i \le d\}$ be the disc of radius $r$ centred at the origin.

If $P_\lambda(\xi^{\{0\}} \text{ survives}) > 0$, then there exist $r > 0$, a number $\delta$ with $0 < \delta < \lambda$ and an integer $L \ge 1$ such that, at the smaller infection rate $\lambda - \delta$, the process started from $D_r$ survives in the slab $[-2L, 2L]^{d-1} \times \mathbb{Z} \times [0, \infty)$ with positive probability:

$$
P_{\lambda - \delta}\bigl(\xi^{D_r} \text{ survives in } [-2L, 2L]^{d-1} \times \mathbb{Z} \times [0, \infty)\bigr) > 0.
$$

## Depends on

- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Expansion

Bezuidenhout and Grimmett prove this statement in §4 by a dynamic block construction, outlined in §3, pp. 1467–1469. A good expansion states its steps as pages, with the prerequisites each one uses. In their notation, $B_k(L) = \{x \in \mathbb{Z}^k : |x_i| \le L \text{ for } 1 \le i \le k\}$ (p. 1470). Fix $\varepsilon > 0$ and assume $P_\lambda(\xi^0 \text{ survives}) > 0$.

1. Lemma (7), pp. 1471–1475. For the disc $D = D_r$ of (6), p. 1470, and the constants $h$, $M$ and $N$ chosen on p. 1471, there exist $L$ and $T$ such that, for each orthant of the top of the space–time box $B_d(L) \times [0, T]$, with probability at least $1 - \varepsilon$, $D \times \{0\}$ is joined inside the box to at least $N$ points of that orthant, and, for each orthant of each side of the box, with probability at least $1 - \varepsilon$, to at least $MN$ points of it, any two at distance at least $h$. The proof uses the FKG inequality, cited on p. 1472, and the lower bounds (10) and (17) on the conditional probability of extinction given few infected points.
2. Lemma (18), pp. 1475–1477. There exist $r > 0$, $L$, $S > 0$ and $\delta > 0$ such that, for every $x \in B_{d-1}(L) \times \{0\}$, with $P_{\lambda - \delta}$-probability greater than $1 - \varepsilon$, $(x + D_r) \times \{0\}$ is joined inside $B_{d-1}(2L) \times [-L, 3L] \times [0, 2S]$ to every point of a translate of $D_r \times \{0\}$ centred in $B_{d-1}(L) \times [L, 2L] \times [S, 2S]$. The rate can be lowered because this event depends only on the configuration inside a finite space–time region, so that its probability depends continuously on $\lambda$, and there are only finitely many choices of $x$.
3. Lemma (19), pp. 1477–1479. Repeating the step of Lemma (18) $k$ times: for $x \in B_{d-1}(L) \times [-2L, 2L]$ and $t \in [0, 2S]$, with $P_{\lambda - \delta}$-probability at least $(1 - \varepsilon)^{2k}$, $(x + D_r) \times \{t\}$ is joined, by paths lying inside the region (20), to every point of a translate of $D_r \times \{0\}$ centred in $B_{d-1}(L) \times (kL + [-2L, 2L]) \times (2kS + [0, 2S])$.
4. Lemma (21), pp. 1479–1481. If the events $G^\pm(x, t)$ built from the construction, p. 1479, have probability greater than $1 - \eta$ for every $x \in B_{d-1}(L) \times [-2L, 2L]$ and $t \in [0, 2S]$, and $\eta$ is small enough, then the process started from the disc survives inside $B_{d-1}(2L) \times \mathbb{Z} \times [0, \infty)$ with positive probability. The proof builds from the construction a two-dimensional discrete-time process and adapts Durrett's contour argument that the critical parameter of a 1-dependent oriented site percolation process is strictly less than $1$ (Durrett (1988), p. 85, as they cite); p. 1481 describes a variant that appeals instead to standard results for ordinary oriented site percolation.

By Lemma (19), for $k > 10$ and $\varepsilon$ with $(1 - \varepsilon)^{2k} > 1 - \eta$, the events $G^\pm(x, t)$ have $P_{\lambda - \delta}$-probability greater than $1 - \eta$, and Lemma (21) then gives the statement, p. 1479.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *Annals of Probability* 18(4) (1990), 1462–1482: §2, pp. 1465–1466 (the rates, survival, the slab process with free boundary conditions, and the statement as their display (3)); §3, p. 1467 (the graphical representation and paths joining sets inside a region of space–time) and pp. 1467–1469 (outline of the proof); §4, p. 1470 (the discs $D_r$ and the boxes $B_d(L)$) and Lemmas (7), (18), (19) and (21), pp. 1471–1481.
