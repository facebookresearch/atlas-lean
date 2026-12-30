# Feller chains from sign-selected increments

Let $(S_k)_{k\ge0}$ be a real walk with $S_0=0$ and increments $X_k=S_k-S_{k-1}$ for every integer $k\ge1$. List the positive integer indices with $S_k>0$ as $p_1<p_2<\cdots$, and those with $S_k\le0$ as $q_1<q_2<\cdots$, each list ending if it is finite. The sign used to select an increment is the sign of its arrival position $S_k$, not of the increment $X_k$.

The upward and downward Feller chains start at $S_0^\uparrow=S_0^\downarrow=0$. For every integer $j\ge1$, when the respective list has at least $j$ entries, define

$$
S_j^\uparrow=\sum_{i=1}^j X_{p_i},\qquad S_j^\downarrow=\sum_{i=1}^j X_{q_i}.
$$

If the respective list has fewer than $j$ entries, set $S_j^\uparrow=+\infty$ on the upward side or $S_j^\downarrow=-\infty$ on the downward side. A visit to zero assigns the arriving increment to the downward chain. The construction is pathwise and does not require independence or a moment condition.

## Depends on

- [Random walks and their path positions](order-statistics-and-gaps-of-random-walks.md)

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/pdf/2007.13991v2), authors' version, §2, pp. 6–7, construction preceding Eq. (2.1) and the convention for an exhausted list at the start of p. 7.
