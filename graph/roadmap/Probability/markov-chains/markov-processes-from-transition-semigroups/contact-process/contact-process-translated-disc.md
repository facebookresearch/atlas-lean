# Reaching a translated disc at a smaller contact-process rate

Use the nearest-neighbour contact process on $\mathbb Z^d$, $d\ge 1$, with death rate one and arrow rate $\lambda>0$ per directed edge. Suppose that under $P_\lambda$ the process started at the origin alone survives with positive probability. Write $B_j(a)=[-a,a]^j\cap\mathbb Z^j$ and $D_r=B_d(r)$; spatial intervals are restricted to lattice sites. Write $D_r(x,t)=(x+D_r)\times\{t\}$. A disc reaches another in a region if each point of the second disc can be reached from the first by a forward path in that region, following arrows and avoiding deaths.

For every $\varepsilon>0$ there exist $r>0$, a positive integer $L$, $S>0$ and $0<\delta<\lambda$ with the following property. For each $x\in B_{d-1}(L)\times\{0\}$, let $E_x$ be the event that $D_r(x,0)$ reaches some $D_r(y,s)$ with

$$
(y,s)\in B_{d-1}(L)\times[L,2L]\times[S,2S]
$$

by paths confined to

$$
B_{d-1}(2L)\times[-L,3L]\times[0,2S].
$$

Then $P_{\lambda-\delta}(E_x)>1-\varepsilon$ for **each** such $x$. The rate reduction is common to all starts; the target disc may depend on the configuration and the start.

## Remarks

The source's claims beyond the statement above.

- Bezuidenhout and Grimmett, §4, pp. 1475–1476, use the boundary counts with error $0<\rho<1$, box height $T$, separation $h$ and top threshold $N$, and set $S=T+h$. At rate $\lambda$, let $\tau$ be the first time $s$ when $D_r(x,0)$ reaches a disc centred in $B_{d-1}(L)\times\{L+r\}$ at time $s$ inside $B_{d-1}(2L)\times[-L,L+2r]\times[0,s]$, with $\tau=\infty$ if there is none. They give $P_\lambda(\tau\le T+h)\ge(1-\rho)^2$.
- On $\{\tau<\infty\}$, let $c$ be the new spatial centre. The strong Markov restart on p. 1476 gives, conditionally on the past through $\tau$, probability at least $1-\rho$ that $D_r(c,\tau)$ reaches at least $N$ points in the selected top orthant of $(c+B_d(L))\times[\tau,\tau+T]$ within this box. Relative to $c$, the orthant has positive last sign and signs opposite to those of $c_1,\ldots,c_{d-1}$, with a fixed choice at zeros.
- The same proof, pp. 1476–1477, gives continuity of $a\mapsto P_a(E_x)$ in the arrow rate for this fixed bounded space–time region. It uses the finitely many possible starts to choose one $\delta$.

## Depends on

- [Boundary counts for the contact process in a space–time box](contact-process-boundary-counts.md) for the graphical law, paths and boxes

## Proof depends on

- [Boundary counts for the contact process in a space–time box](contact-process-boundary-counts.md) for the side and top estimates
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [A future Poisson increment is independent of the natural past](../../../point-processes/poisson-processes/poisson-martingales/poisson-future-increment-independent-of-past.md)
- [Independence of disjoint groups of independent σ-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md) for the disjoint cylinders

## Expansion

Isolate the restart of the graphical clocks at the first reached disc on p. 1476, including the conditional top estimate. Independence of increments at deterministic times alone does not state this restart. Separate the disjoint cylinder trials on p. 1476 from continuity of the finite-region event in the rate on pp. 1476–1477.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *The Annals of Probability* 18(4) (1990), 1462–1482, §§2–3, pp. 1465–1467 (law and paths), §4, pp. 1470–1472 (notation and boundary counts), Lemma (18), p. 1475 and its proof, pp. 1475–1477 (first reached disc, restart and continuity).
