# Lyons: determinantal probability measures are negatively associated

Determinantal probability measures given by positive contractions are negatively associated and stochastically increasing in the kernel.

**Theorem (Lyons).** Let $E$ be a countable set and $Q$ a positive contraction on $\ell^2(E)$ (self-adjoint with $0\le Q\le I$). Let $\Pr^Q$ be the determinantal probability measure on $2^E$, characterized by $\Pr^Q(A\subseteq S)=\det(Q(e,f))_{e,f\in A}$ for all finite $A\subseteq E$. Then:

1. $\Pr^Q$ has negative associations: if $F$ and $G$ are increasing events depending only on the coordinates in disjoint subsets of $E$, then $\Pr^Q(F\cap G)\le\Pr^Q(F)\Pr^Q(G)$; equivalently, if $f$ and $g$ are bounded increasing functions depending only on coordinates in disjoint subsets of $E$, then $\mathbb E^Q[fg]\le\mathbb E^Q[f]\,\mathbb E^Q[g]$;
2. if $Q_1\le Q_2$ are positive contractions, then $\Pr^{Q_1}$ is stochastically dominated by $\Pr^{Q_2}$;
3. if $Q$ is the orthogonal projection onto a closed subspace $H$, then for closed subspaces $H_1\subseteq H_2$ there is a monotone coupling of $\Pr^{P_{H_1}}$ and $\Pr^{P_{H_2}}$.

## Expansion


In the finite projection case, Lyons conditions on whether a single coordinate is included. On each positive-probability branch, the conditional law on the remaining coordinates is again a projection law (proof of Theorem 6.5, pp. 185–186). For countable ground sets, equation (7.1) and the paragraph following Theorem 7.1 (pp. 189–190) give weak convergence of the laws when their projections converge strongly. The remaining steps are to establish finite projection domination (Theorem 6.2, invoked on p. 185) and use it to derive the one-site inequality, spell out the finite negative-association induction, justify the passage to arbitrary measurable increasing events, and develop the dilation and order comparison for general positive contractions.

## Depends on

- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)

## Proof depends on

- [Finite positive-contraction determinantal laws are strongly Rayleigh](../determinantal-and-rayleigh-laws/finite-positive-contraction-law.md)
- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)
- [Conditioning a finite projection determinantal law on one coordinate](finite-projection-law-coordinate-conditioning.md)
- [Weak convergence of determinantal laws under strong convergence of projections](projection-determinantal-law-weak-convergence.md)

## Sources

- R. Lyons, Determinantal probability measures, Publications Mathematiques de l'IHES 98 (2003), 167-212, <https://doi.org/10.1007/s10240-003-0016-0>.
