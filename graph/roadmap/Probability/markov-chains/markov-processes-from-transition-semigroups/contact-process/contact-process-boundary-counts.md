# Boundary counts for the contact process in a space–time box

Fix an integer $d\ge 1$. Under $P_\lambda$, the graphical construction on $\mathbb Z^d$ has independent Poisson processes of deaths at each site (rate one) and arrows along each directed nearest-neighbour edge (rate $\lambda>0$). A path moves forward in time without crossing a death and may follow arrows in their direction. A set reaches a point in a region if such a path within the region starts in the set and ends at the point. Reaching a whole set means reaching each point, possibly from different starting points. Write $\xi^A_t$ for the sites reached at time $t$ from $A\times\{0\}$ without a spatial restriction. Survival means $\xi^A_t\ne\varnothing$ for all $t\ge 0$.

Suppose survival from $\{0\}$ has positive probability. Let $0<\varepsilon<1$ and write $B_j(a)=[-a,a]^j\cap\mathbb Z^j$, with $B_0(a)$ consisting of the empty tuple. Choose a disc $D=D_r=B_d(r)$ of positive integer radius with

$$
P_\lambda(\xi^D\text{ survives})>1-\tfrac12\varepsilon^{2^d+(2d)2^{d-1}}.
$$

Choose $0<h<(1+2d\lambda)^{-1}$. For $C=D,D+r e_d,D-r e_d$, where $e_d$ is the last coordinate vector, consider the probability that $(0,0)$ reaches $C\times\{h\}$ in $C\times[0,h]$. Let $\alpha$ be the minimum of these three probabilities. Take positive integers $M,N$ such that $(1-\alpha)^M<\varepsilon$ and every subset of $\mathbb Z^d$ or $\mathbb Z^{d-1}$ of size at least $N$ contains $M$ points at pairwise supremum distance at least $3r+1$.

For a positive integer $\ell$ and time $s>0$, count points reached from $D\times\{0\}$ in $B_d(\ell)\times[0,s]$ using only time-lines with $\|z\|_\infty<\ell$:

- For $v\in\{-1,1\}^d$, $N_T^v(\ell,s)$ counts the reached points $(z,s)$ on the top with $v_j z_j\ge 0$ for every $j$. The subscript $T$ labels the top.
- For $1\le i\le d$ and $\sigma\in\{-1,1\}$, the face $F_i^\sigma$ has $z_i=\sigma\ell$. Given $u\in\{-1,1\}^{d-1}$, delete coordinate $i$ from $z$ to get $z'$, and require $u_jz'_j\ge 0$ for every $j$. Among reached endpoints $(z,t)$ of arrows from the interior onto this part of the face, $0\le t\le s$, let $N_{F_i^\sigma}^u(\ell,s)$ be the largest number one can select at pairwise distance at least $h$ in the **space–time** supremum norm. The final arrow is allowed, but no travel along a boundary time-line is allowed.

The orthants are closed, so a point on a coordinate hyperplane belongs to each applicable orthant. For $d=1$ each side has just one orthant.

There exist a single positive integer $L$ and a single time $T>0$ such that for every $v$ and every $i,\sigma,u$ as above,

$$
P_\lambda\bigl(N_T^v(L,T)\ge N\bigr)\ge 1-\varepsilon,
\qquad
P_\lambda\bigl(N_{F_i^\sigma}^u(L,T)\ge MN\bigr)\ge 1-\varepsilon.
$$

These are separate probability bounds, not a bound on the intersection.

## Remarks

The source's claims beyond the statement above.

- Bezuidenhout and Grimmett, §4, (6) and the choices on pp. 1470–1471: such a disc exists and $\alpha>0$.
- By (10), p. 1472, for every $t\ge 0$ the conditional probability of extinction given $|\xi^D_t|<2^dN$ is at least $(1+2d\lambda)^{-2^dN}$ whenever the conditioning event has positive probability. On survival, almost surely the size stays at least $2^dN$ from some time on. The authors use the strong Markov property at returns below this threshold.
- In (14), p. 1473, the authors choose nested boxes with radii $\ell_k$ and heights $s_k$ so that $P_\lambda(\sum_v N_T^v(\ell_k,s_k)\ge 2^dN)=1-\varepsilon^{2^d}$. Let $N_k$ be the sum of all top and side orthant counts at $(\ell_k,s_k)$, counting overlaps with multiplicity. By (17), pp. 1474–1475, for $k,\nu\ge 1$ integers with $P_\lambda(N_k<\nu)>0$,

    $$
    P_\lambda(\xi^D\text{ dies out}\mid N_k<\nu)
    \ge \left(\frac{1-2dh\lambda}{1+2d\lambda}\right)^\nu.
    $$

## Depends on

- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Strong Markov property of a compact Feller realization](../strong-markov-property-of-a-compact-feller-realization.md) for the process of occupied sites
- [FKG inequality for increasing events](../../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality-events.md) for finite configurations
- [A future Poisson increment is independent of the natural past](../../../point-processes/poisson-processes/poisson-martingales/poisson-future-increment-independent-of-past.md)

## Expansion

Separate the disc choice (6), the small-population estimate (10) and the conditional boundary estimate (17). State the nested-box selection and the eventual lower bound on the total count in (14)–(15). The correlation step in (13) and (16) needs FKG for events of the graphical Poisson processes, not just the finite Boolean inequality.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *The Annals of Probability* 18(4) (1990), 1462–1482, §§2–3, pp. 1465–1467 (law and paths); §4, pp. 1470–1471 (boxes, orthants, (6) and parameters), Lemma (7), (8)–(9), pp. 1471–1472, and (10)–(17), pp. 1472–1475.
