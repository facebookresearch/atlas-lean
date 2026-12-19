# Brownian limit of the critical random graph breadth-first walk

**Theorem (Aldous, Theorem 3).** Fix $\lambda\in\mathbb R$. For every sufficiently large $n$, take an Erdős–Rényi graph on the labels $1,\ldots,n$ with edge probability $p_n=n^{-1}+\lambda n^{-4/3}$. Explore it with a breadth-first queue. When the queue is empty, take the smallest undiscovered vertex as a new root. At step $i$, process the vertex at the front of the queue and append its previously undiscovered neighbors in increasing label order. Write $c_i$ for the number appended, and set $Z_n(0)=0$ and $Z_n(k)=\sum_{i=1}^k(c_i-1)$ for $1\le k\le n$. Then

$$
\bigl(n^{-1/3}Z_n(\min\{n,\lfloor n^{2/3}s\rfloor\})\bigr)_{s\ge0}
\;\xrightarrow{d}\;
\bigl(B_s+\lambda s-s^2/2\bigr)_{s\ge0}
$$

in the Skorokhod topology on bounded time intervals, where $B$ is a standard Brownian motion.

**Proof idea.** Aldous interpolates the walk by giving discoveries independent uniform times within each processing step. The drift term converges uniformly on bounded rescaled intervals to $\lambda s-s^2/2$. The rescaled martingale has predictable quadratic variation converging to $s$ and jumps tending to zero, so the martingale functional central limit theorem gives the Brownian term (§2.1, equations (16)–(22) and Lemma 6).

## Sources

- D. Aldous, Brownian excursions, critical random graphs and the multiplicative coalescent, Annals of Probability 25 (1997), 812–854, §1.3, equation (4) and Theorem 3 (pp. 814–816), and §2.1, equations (16)–(22) and Lemma 6 (pp. 820–821), <https://doi.org/10.1214/aop/1024404421>.
