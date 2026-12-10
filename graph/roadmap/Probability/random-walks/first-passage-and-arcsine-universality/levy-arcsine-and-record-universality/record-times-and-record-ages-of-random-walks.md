# Record values, record times, and record ages of a random walk

For an $n$-step random walk $(S_0, S_1, \dots, S_n)$, upper records occur at the ascending ladder epochs, partitioning the time horizon $n$ into completed record ages and the age of the last surviving record.

Let $(S_k)_{k \ge 0}$ be a real-valued random walk with $S_0 = 0$ and $S_k = \sum_{j=1}^k X_j$. An entry $S_k$ ($k \ge 0$) is a **strict upper record** if $k = 0$ or $S_k > \max_{0 \le j < k} S_j$. Writing $0 = n_1 < n_2 < \dots$ for the strictly increasing sequence of record times (so $n_{r+1} = \tau_r^+$ are the strict ascending ladder epochs), the **number of records up to step $n$** is

$$
M_n = \max\{r \ge 1 : n_r \le n\} \in \{1, 2, \dots, n + 1\}.
$$

Given $M_n = m$, the **record ages** $(\ell_1, \dots, \ell_m)$ are the inter-record waiting times

$$
\ell_j = n_{j+1} - n_j \ge 1 \quad (1 \le j \le m - 1), \qquad \ell_m = n - n_m \ge 0,
$$

which satisfy the exact time-budget constraint $\sum_{j=1}^m \ell_j = n$. Here $\ell_1, \dots, \ell_{m-1}$ are completed record lifetimes, whereas $\ell_m$ is the age of the last (still unbroken) record at step $n$.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)

## Proof depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)

## Sources

- S. N. Majumdar and R. M. Ziff, *Universal record statistics of random walks and Lévy flights*, Phys. Rev. Lett. 101 (2008), 050601, [APS](https://doi.org/10.1103/PhysRevLett.101.050601).
- C. Godrèche, S. N. Majumdar, and G. Schehr, *Record statistics of a strongly correlated time series: random walks and Lévy flights*, J. Phys. A: Math. Theor. 50 (2017), 333001, Section 3, [IOP](https://doi.org/10.1088/1751-8121/aa71c1).
