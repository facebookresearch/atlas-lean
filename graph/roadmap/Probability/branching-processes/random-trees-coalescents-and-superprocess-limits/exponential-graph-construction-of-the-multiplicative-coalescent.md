# Exponential graph construction of the multiplicative coalescent

**Theorem (Aldous, Proposition 5).** Let $\ell^2_\downarrow$ be the space of nonnegative, nonincreasing, square-summable sequences with the $\ell^2$ metric. Given $x\in\ell^2_\downarrow$, place an independent rate-one exponential variable $\xi_{ij}$ on each unordered pair of distinct positive integers $i<j$. At time $t\ge0$, include the edge $\{i,j\}$ precisely when $\xi_{ij}\le t x_i x_j$. Give each connected component the mass obtained by summing $x_i$ over its vertices, and write $X(x,t)$ for the component masses in decreasing order, padded with zeros when needed. This construction yields a Markov process on $\ell^2_\downarrow$. Its transitions have the Feller continuity property: for each fixed $t\ge0$, if $x^{(m)}\to x$ in $\ell^2_\downarrow$, then $X(x^{(m)},t)\xrightarrow{d}X(x,t)$ in $\ell^2_\downarrow$.

## Sources

- D. Aldous, Brownian excursions, critical random graphs and the multiplicative coalescent, Annals of Probability 25 (1997), 812–854, §1.5, equation (13) and Proposition 5 (p. 818), <https://doi.org/10.1214/aop/1024404421>.
