# Survival of the contact process in a slab at a smaller infection rate

Fix an integer $d \ge 1$ and an infection rate $\lambda > 0$. Build the contact process on $\mathbb{Z}^d$ from Harris's graphical representation: on each time-line $\{x\} \times [0, \infty)$, $x \in \mathbb{Z}^d$, deaths occur at the points of a Poisson process of intensity $1$, and from each time-line to each of the $2d$ adjacent time-lines, directed infection arrows occur at the points of a Poisson process of intensity $\lambda$, all these processes being independent. A set $A \times \{0\}$ is *joined* to a point $(y, t)$ inside a region $C \subseteq \mathbb{Z}^d \times [0, \infty)$ if some path from a point of $A \times \{0\}$ to $(y, t)$ lies in $C$ and moves up time-lines, crossing no death, and along infection arrows. The contact process $\xi^A$ started from the set $A$ of infected sites is $\xi^A_t = \{y : A \times \{0\} \text{ is joined to } (y, t)\}$; in it, an infected site recovers at rate $1$ and attempts to infect each nearest neighbour at rate $\lambda$, changing the target's state only if it is healthy. Write $P_\lambda$ for the law; $\xi^A$ *survives* if $\xi^A_t \ne \emptyset$ for all $t \ge 0$. For an integer $K \ge 1$, the slab $[-K, K]^{d-1} \times \mathbb{Z} \times [0, \infty)$ is the set of $(x, s) \in \mathbb{Z}^d \times [0, \infty)$ with $|x_i| \le K$ for $1 \le i \le d - 1$, and the process $\xi^A$ *survives in the slab* if, for every $t \ge 0$, $A \times \{0\}$ is joined inside the slab to some point $(y, t)$. This is survival of the contact process in the slab with free boundary conditions, in which attempts by a site of the slab to infect a site outside the slab are ignored. When $d = 1$ the slab is all of $\mathbb{Z} \times [0, \infty)$. For $r > 0$, let $D_r = \{z \in \mathbb{Z}^d : |z_i| \le r \text{ for } 1 \le i \le d\}$ be the disc of radius $r$ centred at the origin.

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
- [Boundary counts for the contact process in a space–time box](contact-process-boundary-counts.md)
- [Reaching a translated disc at a smaller contact-process rate](contact-process-translated-disc.md)
- [Iterating a contact-process block crossing](contact-process-composite-block.md)
- [A two-direction block criterion for survival in a slab](contact-process-slab-block-criterion.md)

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *The Annals of Probability* 18(4) (1990), 1462–1482, §4, Lemma (7), pp. 1471–1475; Lemma (18), pp. 1475–1477; Lemma (19) and (20), pp. 1477–1479; the choice of block parameters and Lemma (21), pp. 1479–1481, for (3) on p. 1466.
- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *Annals of Probability* 18(4) (1990), 1462–1482: §1, p. 1463 (attempts at occupied sites); §2, pp. 1465–1466 (the rates, survival, the slab process with free boundary conditions, and the statement as their display (3)); §3, p. 1467 (the graphical representation and paths joining sets inside a region of space–time) and pp. 1467–1469 (outline of the proof); §4, p. 1470 (the discs $D_r$ and the boxes $B_d(L)$) and Lemmas (7), (18), (19) and (21), pp. 1471–1481.
