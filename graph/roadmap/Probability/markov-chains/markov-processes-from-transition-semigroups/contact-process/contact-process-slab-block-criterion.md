# A two-direction block criterion for survival in a slab

Fix an integer $d\ge 1$. For all sufficiently small $\eta>0$ the following criterion holds for the nearest-neighbour contact process on $\mathbb Z^d$. Write $P_a$ for its graphical law with death rate one and arrow rate $a>0$ per directed edge. Let $r,S>0$, let $L$ be a positive integer and fix an integer $k>10$. Write $B_j(b)=[-b,b]^j\cap\mathbb Z^j$, $D=B_d(r)$ and $D_r(x,t)=(x+D)\times\{t\}$. For integers $p,q$ with $q\ge 0$ and $p+q$ even, put

$$
W_{p,q}=B_{d-1}(L)\times\bigl(pkL+[-2L,2L]\bigr)\times\bigl(2qkS+[0,2S]\bigr),
$$

with spatial intervals restricted to lattice sites. For $\sigma\in\{-1,1\}$ define two regions, reflected into each other across $z_d=0$:

$$
\mathcal R^\sigma=B_{d-1}(2L)\times
\left\{(z_d,s)\in\mathbb Z\times[0,(2k+2)S]:
\left|z_d-\sigma\frac{L}{2S}s\right|\le 5L\right\}.
$$

For $(x,t)\in W_{0,0}$ let $G^\sigma(x,t)$ be the event that for some $(y,s)\in W_{\sigma,1}$, every point of $D_r(y,s)$ is reachable from $D_r(x,t)$ by forward graphical paths in $\mathcal R^\sigma$.

Suppose that for every $(x,t)\in W_{0,0}$ and each sign separately,

$$
P_a\bigl(G^\sigma(x,t)\bigr)>1-\eta.
$$

Then with positive $P_a$-probability, $D\times\{0\}$ reaches some point at every time $s\ge 0$ by paths confined to $B_{d-1}(2L)\times\mathbb Z\times[0,\infty)$.

## Remarks

The source's claims beyond the statement above.

- Bezuidenhout and Grimmett, §4, p. 1479: under positive survival from the origin at rate $\lambda$, choose $0<\varepsilon<1$ with $(1-\varepsilon)^{2k}>1-\eta$. With the parameters of the iterated crossing, both uniform bounds hold at $a=\lambda-\delta$.
- In the comparison on p. 1480, site $i$ of generation $n$ uses $W_{2i-n,n}$, $0\le i\le n$. Its record consists of an activity indicator $I_n(i)$ and, when active, the centre of the earliest disc reached there. The initial record is active at the space–time origin. A site at the next level can be reached from active parents $i-1$ or $i$, using the union of the regions $\mathcal R^\sigma$ translated by $(pkL e_d,2qkS)$ over the window indices above, where $e_d$ is the last coordinate vector. Out-of-range indices are inactive.
- For the history $\mathcal F_n$ of the records through generation $n$, the strong Markov restart bound on p. 1480 is

    $$
    P_a\bigl(I_{n+1}(i)=1\mid\mathcal F_n\bigr)
    \ge (1-\eta)\mathbf 1_{\{I_n(i-1)+I_n(i)>0\}}.
    $$

    The authors use $k>10$ for separation: given $\mathcal F_n$, next-level records at indices more than one apart are independent. Their contour comparison with one-dependent oriented site percolation gives positive probability of activity at every generation for sufficiently small $\eta$ (pp. 1480–1481). They also describe a variant with conditionally independent site tests on p. 1481.

## Depends on

- [Boundary counts for the contact process in a space–time box](contact-process-boundary-counts.md) for the graphical law and reachability
- [Iterating a contact-process block crossing](contact-process-composite-block.md) for the starting window and disc notation

## Proof depends on

- [Reaching a translated disc at a smaller contact-process rate](contact-process-translated-disc.md) for the graphical restart
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Independence of disjoint groups of independent σ-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)

## Expansion

Separate the stopped exploration and its conditional estimates on p. 1480 from the oriented site percolation comparison on pp. 1480–1481. The latter needs a contour bound for the generation-by-generation construction with conditional dependence between neighbours, not a criterion for independent sites alone.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *The Annals of Probability* 18(4) (1990), 1462–1482, §§2–3, pp. 1465–1467 (slab and paths), §4, p. 1479 (reflection convention immediately after the definition of $V^\pm$, events $G^\pm$ and Lemma (21)), Figure 6 and proof, pp. 1480–1481.
