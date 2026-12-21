# Lyons: determinantal probability measures are negatively associated

Determinantal probability measures given by positive contractions are negatively associated and stochastically increasing in the kernel.

**Theorem (Lyons).** Let $E$ be a countable set and $Q$ a positive contraction on $\ell^2(E)$ (self-adjoint with $0\le Q\le I$). Let $\Pr^Q$ be the determinantal probability measure on $2^E$, characterized by $\Pr^Q(A\subseteq S)=\det(Q(e,f))_{e,f\in A}$ for all finite $A\subseteq E$. Then:

1. $\Pr^Q$ has negative associations: if $F$ and $G$ are increasing events depending only on the coordinates in disjoint subsets of $E$, then $\Pr^Q(F\cap G)\le\Pr^Q(F)\Pr^Q(G)$; equivalently, if $f$ and $g$ are bounded increasing functions depending only on coordinates in disjoint subsets of $E$, then $\mathbb E^Q[fg]\le\mathbb E^Q[f]\,\mathbb E^Q[g]$;
2. if $Q_1\le Q_2$ are positive contractions, then $\Pr^{Q_1}$ is stochastically dominated by $\Pr^{Q_2}$;
3. if $Q$ is the orthogonal projection onto a closed subspace $H$, then for closed subspaces $H_1\subseteq H_2$ there is a monotone coupling of $\Pr^{P_{H_1}}$ and $\Pr^{P_{H_2}}$.

## Expansion

Represent determinantal measures for finite E as images of exterior algebra computations and reduce general positive contractions to projections by a dilation to a larger set. Prove negative association for projection measures via the strong Rayleigh property of their generating polynomials, then pass to contractions. Prove stochastic domination by realizing the larger projection as the smaller one plus an orthogonal piece, and extend to countable E by weak limits.

## Depends on

- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)

## Proof depends on

- [Finite positive-contraction determinantal laws are strongly Rayleigh](../determinantal-and-rayleigh-laws/finite-positive-contraction-law.md)
- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)

## Sources

- R. Lyons, Determinantal probability measures, Publications Mathematiques de l'IHES 98 (2003), 167-212, <https://doi.org/10.1007/s10240-003-0016-0>.
