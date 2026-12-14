# The flat case: exact gate bound for the Hamiltonian cycle polynomial and the permanent

Let $K$ be a field. Following the source, $K$ is in the *flat case* if all finite subsets of all Euclidean spaces, with their metrics, are *prices over $K$*. For $m\ge1$ let $H_m$ and $P_m$ be the Hamiltonian cycle polynomial $H_m=\sum_\sigma\prod_{i}x_{i,\sigma(i)}$ over the permutations $\sigma$ of $\{1,\dots,m\}$ that are a single cycle on the whole index set (for $m=1$ the identity permutation of $\{1\}$ counts as a single cycle, so $H_1=x_{1,1}$), and the permanent $P_m=\sum_\sigma\prod_i x_{\sigma(i),i}$ over all permutations, polynomials in $m^2$ independent variables over $K$.

**Theorem.** Let $K$ be a field in the flat case.

1. There is $m_0$ such that for every $m\ge m_0$ every exact [gate-list circuit](gate-lists-for-polynomial-families.md) over $K$ for $H_m$ has more than $2^{(\log_2 m)^{4/3}/1600^2}$ gates.
2. If $2\ne0$ in $K$, there is $m_0$ such that for every $m\ge m_0$ every exact gate-list circuit over $K$ for $P_m$ has more than $2^{(\log_2 m)^{4/3}/1600^2}$ gates.

Item 1 has no assumption on the characteristic of $K$.

## Depends on

- [Gate-list circuits](gate-lists-for-polynomial-families.md)

## Proof depends on

- [The Hamiltonian cycle polynomial is complete for grid sums](the-hamiltonian-cycle-polynomial-is-complete-for-grid-sums.md)
- [The permanent is complete for grid sums](the-permanent-is-complete-for-grid-sums.md)

## Expansion

The page is not ready because the notion of a price over $K$ is not stated on any page. In the source it is the following: for a finite set $V$ of parties, the prices are the closure, for pointwise limits, of the multiples $c\,d_\Phi$ with $c\ge0$ of the metrics $d_\Phi(u,v)$ of the spectral points $\Phi$ over $V$; a function $w$ on pairs of any set is a price if its pull-backs to finite sets are prices. The page needs a page for spectral points over a field $K$ and one for prices, from the source's Lean definitions (`Nc/Price/Basic.lean`, `Ov/Core/Spec.lean`). The proof in the source goes through a bound for every family complete for grid sums, with blow-up $\kappa$ ($\kappa=3$ for the permanent by the proposition on grids, $\kappa=40$ for $\mathrm{HC}$), obtained from the rate theorem for projections (`rate_of_projection` and `prop_flat_rate`); those steps need their own pages before this statement can be marked ready. The source states the Hamiltonian cycle clause and the permanent clause as separate declarations (`flat_rate_hc` and `thm_flat_rate`), so this page is expected to be split into a page for $H_m$ and a page for $P_m$ when it is expanded.

## Sources

- Anthropic, [Paper: Theorem thm:flat-rate, as `thm_flat_rate`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Rate.lean#L409-L415): "In the flat case there is m₀ such that for m ≥ m₀ every circuit over k for PERM_m has more than 2^((log m)^(4/3)/1600²) gates." (the permanent clause, with $2\ne0$).
- Anthropic, [The flat case for HC, in every characteristic, as `flat_rate_hc`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L50-L54), and [the definition of the flat case](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L39-L40) with its [reformulation as a statement on finite subsets of Euclidean spaces](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L48-L59).
