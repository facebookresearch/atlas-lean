# Order statistics and gaps of a one-dimensional random walk

Ordering the $n + 1$ positions $(S_0, S_1, \dots, S_n)$ of a one-dimensional random walk from largest to smallest defines its descending order statistics $M_{k,n}$ and near-extreme gaps $d_{k,n} = M_{k,n} - M_{k+1,n}$.

Let $S_0 = 0$ and $S_j = \sum_{r=1}^j X_r$ ($1 \le j \le n$) be an $n$-step real-valued random walk ($n \ge 1$). Let

$$
M_{1,n} \ge M_{2,n} \ge \dots \ge M_{n+1,n}
$$

be the permutation of the $(n + 1)$-tuple $(S_0, S_1, \dots, S_n)$ in nonincreasing order; thus $M_{1,n} = \max_{0 \le j \le n} S_j$ is the global maximum, $M_{2,n}$ is the second-largest position, and $M_{k,n}$ is the **$k$-th descending order statistic** ($1 \le k \le n + 1$). For each $k \in \{1, \dots, n\}$, the **$k$-th gap** (or **$k$-th spacing**) between consecutive upper order statistics is

$$
d_{k,n} = M_{k,n} - M_{k+1,n} \ge 0.
$$

## Remarks

The source's claims beyond the statement above. Schehr and Majumdar (p. 1, paragraph defining the ranked positions) write ‘$M_{1,n}>...>M_{k,n}>...>M_{n+1,n}$’ for their continuous-jump model.

The pointwise definition here retains repeated positions, so ties give zero gaps. The condition $n\ge 1$ ensures that a first gap exists; a walk of zero steps would have one rank and no gaps.

## Sources

- G. Schehr and S. N. Majumdar, *Universal order statistics of random walks*, Phys. Rev. Lett. 108 (2012), 040601, [APS](https://doi.org/10.1103/PhysRevLett.108.040601); [arXiv v2, p. 1 and Figure 1](https://arxiv.org/pdf/1111.3564v2#page=1).
- S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013), 070601, [APS](https://doi.org/10.1103/PhysRevLett.111.070601).
