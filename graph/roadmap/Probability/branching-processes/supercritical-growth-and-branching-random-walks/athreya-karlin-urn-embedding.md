# Athreya-Karlin embedding of generalized Polya urns

A generalized Pólya urn can be embedded in a continuous-time multitype branching process, which yields almost sure laws of large numbers and Gaussian fluctuations for its composition.

**Theorem (Athreya–Karlin embedding).** Consider an urn with balls of $d$ colours and random replacement: when a ball of colour $i$ is drawn (uniformly among the balls present), it is returned together with $\xi_{ij}\ge0$ balls of colour $j$, $j=1,\dots,d$, where the random vectors $\xi_{i\cdot}$ are independent of the past, have law depending only on $i$, and have finite second moments. Let $A=(\mathbb E\xi_{ij})$ be irreducible with Perron root $\lambda_1>0$ and left Perron eigenvector $v$ normalized by $\sum_jv_j=1$, and let $\lambda_2$ be an eigenvalue of $A$ of second largest real part. Let $U_n\in\mathbb R^d$ be the composition after $n$ draws, started from $U_0\ne0$. Then:

1. there is a continuous-time multitype Markov branching process $X(t)$ in which a particle of type $i$ lives an exponential time with mean one and is replaced by $\delta_i+\xi_{i\cdot}$, such that $U_n=X(\tau_n)$ where $\tau_n$ is the $n$-th split time;
2. $U_n/|U_n|\to v$ almost surely, where $|U_n|=\sum_jU_{n,j}$;
3. if $\operatorname{Re}\lambda_2<\lambda_1/2$, then $n^{-1/2}(U_n-n\lambda_1v)$ converges in distribution to a centered Gaussian vector.

## Expansion

Construct the continuous-time branching process with exponential lifetimes and show that its embedded jump chain is the urn. Apply the multitype Kesten-Stigum theorem to the branching process to get exponential growth along the Perron direction. Transfer the almost sure limit to the urn through the split times, whose growth is logarithmic in n. Prove the central limit theorem by martingale methods on the projections onto the non-Perron eigenspaces, using the spectral gap condition.

## Depends on

- [Mean identity for multitype Galton–Watson processes](../galton-watson-process/multitype-galton-watson-processes.md)
- [Pólya urn predictive law is invariant under reordering](../../bayesian-statistics/blackwell-macqueen-urn/polya-urn-predictive-comp-perm.md)

## Proof depends on

- [Normalized growth of supercritical multitype Galton–Watson processes](../galton-watson-process/normalized-growth-of-multitype-galton-watson-pro.md)
- [Mean matrix of a multitype Galton–Watson process](../galton-watson-process/mean-matrix.md)

## Sources

- K. B. Athreya and S. Karlin, Embedding of urn schemes into continuous time Markov branching processes and related limit theorems, Annals of Mathematical Statistics 39 (1968), 1801-1817, <https://doi.org/10.1214/aoms/1177698013>.
- S. Janson, Functional limit theorems for multitype branching processes and generalized Polya urns, Stochastic Processes and their Applications 110 (2004), 177-245, <https://doi.org/10.1016/j.spa.2003.12.002>.
