# Brandão–Horodecki: exponential decay of correlations implies an area law in one dimension

Brandão and Horodecki proved that any pure state of qubits on a ring with exponentially decaying correlations, in the operator-norm sense, satisfies an area law: the entanglement entropy of every interval is bounded by a constant depending only on the correlation length and the decay onset length.

**Theorem (Brandão–Horodecki, 2015).** For regions $X, Y$ of a state $\rho$ on $n$ qubits define

$$
\mathrm{Cor}(X : Y) = \max_{\|M\| \le 1, \, \|N\| \le 1} \bigl|\mathrm{tr}\bigl((M \otimes N)(\rho_{XY} - \rho_X \otimes \rho_Y)\bigr)\bigr|,
$$

with $M$ acting on $X$, $N$ on $Y$ and $\|\cdot\|$ the operator norm. The state has $(\xi, l_0)$-exponential decay of correlations if $\mathrm{Cor}(X : Y) \le 2^{-l/\xi}$ for every $l \ge l_0$ and all regions $X, Y$ separated by more than $l$ sites. There are universal constants $C, c, c' > 0$ such that the following holds. Let $|\psi\rangle$ be a pure state of $n$ qubits on a ring with $(\xi, l_0)$-exponential decay of correlations and $n \ge C l_0/\xi$. Then:

(a) for every connected region $X$ and every $l \ge 8\xi$, the smooth max-entropy satisfies $H_{\max}^{\varepsilon}(\rho_X) \le c' l_0 \exp(c\, \xi \log \xi) + l$ with smoothing $\varepsilon = 2^{-l/(8\xi)}$, where $H_{\max}^{\varepsilon}(\rho_X) = \min \log_2 \mathrm{rank}(\tilde\rho_X)$ over states $\tilde\rho_X$ within purified distance $\varepsilon$ of $\rho_X$;

(b) for every connected region $X$, the von Neumann entropy satisfies $S(\rho_X) = -\mathrm{tr}(\rho_X \log_2 \rho_X) \le c' l_0 \exp(c\, \xi \log \xi)$, independent of $n$ and of the length of $X$;

(c) for every $\delta \in (0, 1)$ there is a matrix product state $|\phi\rangle$ with $|\langle\psi|\phi\rangle| \ge 1 - \delta$ whose bond dimension is bounded by a polynomial in $n$ and $1/\delta$, with degree and prefactor depending only on $\xi$ and $l_0$.

## Expansion

The proof uses the state-merging and decoupling characterization of correlations: if an interval had large smooth max-entropy, a single-shot quantum information argument based on random measurements would produce correlations, between regions far apart, that exceed the decay bound. An iteration over scales, using smooth min- and max-entropies and saturation of mutual information on intermediate regions, yields (a). Part (b) follows by bounding the eigenvalue tail of $\rho_X$ with (a) for all $l$ and maximizing the entropy under these tail constraints. Part (c) follows from (a) by truncating every cut of the ring to the approximate support given by the smooth max-entropy bound and controlling the accumulated error in the overlap.

Key unstated prerequisites needed before this node is ready for formalization:

- Smooth min- and max-entropies with the purified distance, state merging and decoupling by random measurements.
- Saturation of mutual information over growing regions in one-dimensional states.
- Matrix product state approximation from bounds on smooth max-entropies or eigenvalue tails across all cuts.

## Depends on

- [Exponential clustering of ground-state correlations in gapped spin systems](exponential-clustering-of-correlations-in-gapped-systems.md)
- [Matrix product state (MPS) and bond dimension](../matrix-product-states-and-parent-hamiltonians/matrix-product-state-and-bond-dimension.md)

## Proof depends on

- [Hastings 1D area law for gapped local Hamiltonians](hastings-1d-area-law-for-gapped-hamiltonians.md)
- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)

## Sources

- F. G. S. L. Brandão and M. Horodecki, “Exponential Decay of Correlations Implies Area Law”, *Communications in Mathematical Physics* 333(2) (2015 issue; published online 2014), 761–798, [doi:10.1007/s00220-014-2213-8](https://doi.org/10.1007/s00220-014-2213-8) (Section I for the correlation function and the $(\xi, l_0)$ decay definition; Section II: Theorem 1 for the smooth max-entropy bound, Corollary 2 for the entropy area law, Corollary 3 for the matrix product state approximation; numbering of the arXiv version [arXiv:1206.2947](https://arxiv.org/abs/1206.2947)).
