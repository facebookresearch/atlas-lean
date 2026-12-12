# The contracting case: exact gate bound for the Hamiltonian cycle polynomial and the permanent

Let $K$ be a field. Following the source, $K$ is in the *contracting case* if there are an integer $\mu\ge2$ and a real $s$ with $1\le s$ and $s^2<\mu$ such that $D(\mu)\le s\,D(1)$ for all prices over $K$ on $\mathrm{Mat}_\mu(\mathbb F_2)$, where $D(r)^2$ is the mean of $|a,a+W|^2$ over all matrices $a$ and all matrices $W$ of rank $r$. For $m\ge1$ let $\mathrm{HC}_m$ and $\mathrm{PERM}_m$ be the Hamiltonian cycle polynomial $\mathrm{HC}_m=\sum_\sigma\prod_{i}x_{i,\sigma(i)}$ over the permutations $\sigma$ of $\{1,\dots,m\}$ that are a single cycle on the whole index set, and the permanent $\mathrm{PERM}_m=\sum_\sigma\prod_i x_{\sigma(i),i}$ over all permutations, polynomials in $m^2$ independent variables over $K$.

**Theorem.** Let $K$ be a field in the contracting case.

1. There are $c>0$ and $m_0$ such that for every $m\ge m_0$ every exact [gate-list circuit](gate-lists-for-polynomial-families.md) over $K$ for $\mathrm{HC}_m$ has more than $2^{c(\log_2 m)^2/\log_2\log_2 m}$ gates, in every characteristic.
2. If $2\ne0$ in $K$, there are $c>0$ and $m_0$ such that for every $m\ge m_0$ every exact gate-list circuit over $K$ for $\mathrm{PERM}_m$ has more than $2^{c(\log_2 m)^2/\log_2\log_2 m}$ gates.

The constant $c$ depends on $K$.

## Depends on

- [Gate-list circuits](gate-lists-for-polynomial-families.md)

## Proof depends on

- [The Hamiltonian cycle polynomial is complete for grid sums](the-hamiltonian-cycle-polynomial-is-complete-for-grid-sums.md)
- [The permanent is complete for grid sums](the-permanent-is-complete-for-grid-sums.md)

## Expansion

The page is not ready because the notion of a price over $K$ is not stated on any page; see the [flat case](the-flat-case-exact-gate-bound.md), which needs the same pages for spectral points and prices over a field. The proof in the source goes through a bound for every family complete for grid sums: if $(G_S)$ is complete for grid sums, then for some $C$ and $M_1$, for every $M\ge M_1$ and every $a$ with $(\log M)^{Ca}\le M$ there is no circuit with $M^a$ gates for $G_M$ (`contracting_complete`), from which the displayed bound follows (`quasi_of_exponents`). That step needs a page of its own, as does the machinery of the contracting case behind `contracting_complete` (accumulators and scales, `Paper/Scales.lean`).

## Sources

- Anthropic, [Paper: Theorem thm:contracting, as `thm_contracting`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Scales.lean#L156-L163): "In the contracting case there are c > 0 and m₀ such that for m ≥ m₀ every circuit over k for PERM_m has more than 2^(c(log m)²/log log m) gates." (the permanent clause, with $2\ne0$).
- Anthropic, [The contracting case for HC, in every characteristic, as `contracting_hc`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L56-L61), and [Paper: Definition def:cases](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L49-L59) of the flat and the contracting case.
