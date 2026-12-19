# Large critical components meet an initial block of labels

**Lemma (Aldous, Lemma 9).** Fix $\lambda\in\mathbb R$ and $\varepsilon>0$. For sufficiently large $n$, let $G_n$ be the Erdős–Rényi graph on $1,\ldots,n$ with edge probability $n^{-1}+\lambda n^{-4/3}$. For $y>0$, let $E_{n,y}$ be the event that some component has at least $\varepsilon n^{2/3}$ vertices and contains no vertex with label at most $y n^{1/3}$. Then

$$
\lim_{y\to\infty}\limsup_{n\to\infty}\mathbb P(E_{n,y})=0.
$$

**Proof idea.** Conditional on component sizes, the vertex labels are exchangeable. Aldous compares the expected number of large components whose minimum label is above $yn^{1/3}$ with the expected number whose minimum label is at most $n^{1/3}$. The limiting comparison factor is at most $e^{-\varepsilon y}/(1-e^{-\varepsilon})$. The expected total number of large components is uniformly bounded in $n$, so the expected number missed by the label cutoff tends to zero in the stated order of limits.

## Sources

- D. Aldous, Brownian excursions, critical random graphs and the multiplicative coalescent, Annals of Probability 25 (1997), 812–854, §2.3, Lemma 9 and its proof, including equation (33) (p. 826), <https://doi.org/10.1214/aop/1024404421>.
