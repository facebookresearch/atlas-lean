# Vague convergence of critical component start times and sizes

**Lemma (Aldous, Lemma 8).** Fix $\lambda\in\mathbb R$. For sufficiently large $n$, let $G_n$ be the Erdős–Rényi graph on $1,\ldots,n$ with edge probability $n^{-1}+\lambda n^{-4/3}$. Order its $K_n$ components by increasing smallest label. Let $C_{n,i}$ be the size of component $i$ and $S_{n,i}=\sum_{j<i}C_{n,j}$ the number of vertices in the preceding components. For a standard Brownian motion $B$, put $W_s=B_s+\lambda s-s^2/2$ and $R_s=W_s-\min_{0\le u\le s}W_u$. Let $\mathcal E$ be the set of excursion intervals $(l,r)$ of $R$ above zero. Then

$$
\sum_{i=1}^{K_n}\delta_{(n^{-2/3}S_{n,i},\,n^{-2/3}C_{n,i})}
\;\xrightarrow{d}\;
\sum_{(l,r)\in\mathcal E}\delta_{(l,\,r-l)}
$$

as counting measures with the vague topology on $[0,\infty)\times(0,\infty)$, where $\delta_z$ denotes unit mass at $z$.

**Proof idea.** In the breadth-first walk, the end of component $i$ is the first visit to level $-i$, so the gaps between these visits encode the component sizes (equations (6)–(7)). Lemma 7 matches such intervals to excursions under locally uniform convergence when successive limiting excursions have strictly decreasing starting levels and the complement of the excursion intervals has zero Lebesgue measure. Aldous obtains these properties for $W$ by absolute continuity with respect to Brownian motion on bounded intervals.

## Proof depends on

- [Brownian limit of the critical random graph breadth-first walk](brownian-limit-of-the-critical-random-graph-breadth-first-walk.md)

## Sources

- D. Aldous, Brownian excursions, critical random graphs and the multiplicative coalescent, Annals of Probability 25 (1997), 812–854, §1.3, equations (6)–(7) (p. 816), and §2.3, Lemmas 7–8 (pp. 824–825), <https://doi.org/10.1214/aop/1024404421>.
