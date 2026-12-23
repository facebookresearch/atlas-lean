# Iterating a contact-process block crossing

Let $d\ge 1$ be an integer. Suppose the contact process on $\mathbb Z^d$ with death rate one and arrow rate $\lambda>0$ per directed nearest-neighbour edge survives from the origin with positive probability. Fix $0<\varepsilon<1$ and use the parameters $r,L,S,\delta$ of the [translated-disc estimate](contact-process-translated-disc.md) for this error. Write $B_j(a)=[-a,a]^j\cap\mathbb Z^j$ and $D_r(x,t)=(x+B_d(r))\times\{t\}$. Spatial intervals below contain only integers. Define the window of starting centres by

$$
W=B_{d-1}(L)\times[-2L,2L]\times[0,2S].
$$

For each integer $k\ge 1$ and each $(x,t)\in W$, with $P_{\lambda-\delta}$-probability at least $(1-\varepsilon)^{2k}$, there is a centre

$$
(y,s)\in B_{d-1}(L)\times\bigl(kL+[-2L,2L]\bigr)\times\bigl(2kS+[0,2S]\bigr)
$$

such that every point of $D_r(y,s)$ is reachable from $D_r(x,t)$ by forward graphical paths within

$$
\mathcal S_k=\bigcup_{j=0}^{k-1}
 B_{d-1}(2L)\times\bigl(jL+[-3L,4L]\bigr)\times\bigl(2jS+[0,4S]\bigr).
$$

In particular, one block gives a lower bound of $(1-\varepsilon)^2$ for reaching a disc with centre in $B_{d-1}(L)\times[-L,3L]\times[2S,4S]$ inside $B_{d-1}(2L)\times[-3L,4L]\times[0,4S]$.

## Remarks

The source's claims beyond the statement above.

Bezuidenhout and Grimmett, §4, pp. 1477–1479, Figures 4–5, describe five starting regions for one block. A positive move uses the translated-disc estimate in the last coordinate; a negative move uses its reflection. The new time is between $S$ and $2S$ later, and the last coordinate changes by an amount in $[L,2L]$ or $[-2L,-L]$, respectively. With $u=x_d$, the first moves are:

1. $S\le t\le 2S$, $-2L\le u\le L$: positive.
2. $S\le t\le 2S$, $L\le u\le 2L$: negative.
3. $0\le t\le S$, $-2L\le u\le 0$: positive.
4. $0\le t\le S$, $L\le u\le 2L$: negative.
5. $0\le t\le S$, $0\le u\le L$: positive.

In the last three cases a first arrival before $2S$ calls for a second move, restarting at the earliest reached disc by the strong Markov property. Cases 1 and 2 give the direction for a restart in $W$; Figure 5(v) also shows the negative move from $[2L,3L]\times[S,2S]$ in the last space and time coordinates. The authors use the strong Markov property again between blocks (p. 1479).

## Depends on

- [Reaching a translated disc at a smaller contact-process rate](contact-process-translated-disc.md) for the common parameters and the disc connection event

## Proof depends on

- [Reaching a translated disc at a smaller contact-process rate](contact-process-translated-disc.md) for the crossing in either direction and the graphical restart at a reached disc
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *The Annals of Probability* 18(4) (1990), 1462–1482, §3, p. 1467 (paths), §4, Lemma (18), pp. 1475–1477 (parameters), Lemma (19) and (20), p. 1477, Figures 3–5 and the five cases, pp. 1477–1479.
