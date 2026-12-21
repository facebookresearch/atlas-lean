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

## Expansion

Bezuidenhout and Grimmett prove this statement in §4 by a dynamic block construction, outlined in §3, pp. 1467–1469. A good expansion states its steps as pages, with the prerequisites each one uses. In their notation, $B_k(L) = \{x \in \mathbb{Z}^k : |x_i| \le L \text{ for } 1 \le i \le k\}$ (p. 1470). Assume $P_\lambda(\xi^0 \text{ survives}) > 0$ and take the error parameter $0<\varepsilon<1$ for the block estimates (pp. 1477–1479).

1. **Interior-to-boundary counts and Lemma (7), pp. 1470–1475.** For the disc $D=D_r$ of (6) and the parameters $h,M,N$ on p. 1471, state the existence of one integer $L$ and one time $T>0$ that give (8)–(9) separately for each closed orthant, with points on the coordinate hyperplanes included (pp. 1470–1471). In the top orthant indexed by $v\in\{-1,1\}^d$, $N_T^v(L,T)$ counts lattice points at time $T$ joined from $D\times\{0\}$ through the interior of $B_d(L)\times[0,T]$. In a side orthant indexed by $u\in\{-1,1\}^{d-1}$ of a face $F_i^\pm$, $N_{F_i^\pm}^u(L,T)$ is the largest size of a set of reachable endpoints of arrows from the spatial interior to the face, with any two points at distance at least $h$ in the space–time supremum norm. The paths to these arrows use the interior, not the boundary time-lines. The bounds are $P_\lambda(N_T^v(L,T)\ge N)\ge1-\varepsilon$ and $P_\lambda(N_{F_i^\pm}^u(L,T)\ge MN)\ge1-\varepsilon$. The proof prerequisites include the FKG inequality (p. 1472), the conditional extinction estimates (10) and (17), and the strong Markov step for the times when the infected set becomes small (p. 1472).
2. **The translated disc and Lemma (18), pp. 1475–1477.** There exist $r>0$, $L\in\mathbb N$, $S>0$ and $\delta>0$ such that for every $x\in B_{d-1}(L)\times\{0\}$, with $P_{\lambda-\delta}$-probability greater than $1-\varepsilon$, $(x+D_r)\times\{0\}$ is joined inside $B_{d-1}(2L)\times[-L,3L]\times[0,2S]$ to every point of a translate of $D_r\times\{0\}$ centred in $B_{d-1}(L)\times[L,2L]\times[S,2S]$. State the strong Markov restart at the first reached copy of the disc (p. 1476) and the continuity in $\lambda$ of the finite-region event used for the uniform lower-rate bound (pp. 1476–1477).
3. **The composite block and Lemma (19), pp. 1477–1479.** State the one-block step for the five starting regions of Figures 4–5, including the second application of Lemma (18) where needed and the strong Markov restart. The one-block bound is $(1-\varepsilon)^2$. In Lemma (19), for $k\ge1$, $x\in B_{d-1}(L)\times[-2L,2L]$ and $t\in[0,2S]$, with $P_{\lambda-\delta}$-probability at least $(1-\varepsilon)^{2k}$, $(x+D_r)\times\{t\}$ is joined to every point of a translate of $D_r\times\{0\}$ centred in $B_{d-1}(L)\times(kL+[-2L,2L])\times(2kS+[0,2S])$. The paths are confined to (20):

    $$
    \bigcup_{j=0}^{k-1} B_{d-1}(2L)\times(jL+[-3L,4L])\times(2jS+[0,4S]).
    $$

4. **The uniform block events and Lemma (21), pp. 1479–1481.** For an integer $k>10$ (the separation condition for translated regions on p. 1480), state the two events $G^\pm(x,t)$ of p. 1479, with the paths in the slanted regions $\mathcal R^\pm$ and the uniform probability bound greater than $1-\eta$ over $x\in B_{d-1}(L)\times[-2L,2L]$ and $t\in[0,2S]$. For sufficiently small $\eta>0$, Lemma (21) gives positive survival probability from the disc inside $B_{d-1}(2L)\times\mathbb Z\times[0,\infty)$. State the stopped restart and conditional dependence bound of p. 1480 and the oriented-percolation criterion: the proof adapts the contour argument for 1-dependent oriented site percolation (Durrett (1988), p. 85, as cited by the authors); p. 1481 also describes a variant using ordinary oriented site percolation.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *Annals of Probability* 18(4) (1990), 1462–1482: §1, p. 1463 (attempts at occupied sites); §2, pp. 1465–1466 (the rates, survival, the slab process with free boundary conditions, and the statement as their display (3)); §3, p. 1467 (the graphical representation and paths joining sets inside a region of space–time) and pp. 1467–1469 (outline of the proof); §4, p. 1470 (the discs $D_r$ and the boxes $B_d(L)$) and Lemmas (7), (18), (19) and (21), pp. 1471–1481.
