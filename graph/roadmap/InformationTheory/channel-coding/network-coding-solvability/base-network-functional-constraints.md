# The base-network constraints characterize the Fano–non-Fano condition

Fix an integer $q\ge 2$. Let $A_1,A_2,A_3,A_{12},A_{13},A_{23},A_{123}$ be jointly distributed, with $A_1,A_2,A_3$ independent and each uniform on a support of size $q$, and each of the other four variables supported on at most $q$ values. They satisfy the Fano–non-Fano condition if and only if for every $1\le i<j\le 3$, with $k$ the unique element of $\{1,2,3\}\setminus\{i,j\}$, $A_{ij}$ is almost surely a function of $(A_i,A_j)$ and $A_k$ is almost surely a function of $(A_{ij},A_{123})$. Here $ij$ is the label formed by concatenating $i$ and $j$.

## Depends on

- [The Fano–non-Fano condition for seven random variables](fano-non-fano-condition.md)

## Proof depends on

- [Recovering a signal from an independent decoded output](recover-signal-at-equal-cardinality.md)
- [Three-source independence suffices in the Fano–non-Fano condition](fano-non-fano-reduction.md)

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), 3493–3510, doi:10.1109/TIT.2023.3247570; arXiv:2205.11461v3, Section IV.B, Proposition 26 and Figure 2, p. 13.
