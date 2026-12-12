# The Hamiltonian cycle polynomial is complete for grid sums

Let $N$, $V$ and $K$ be finite sets, let $v:N\to V$ and $w:N\to K$ be surjections, let $R$ be a commutative ring, and let $W_n(x,r)\in R$ for $n\in N$ and $x,r\in\{0,1\}$. The *grid sum* is

$$\sum_{x:V\to\{0,1\}}\ \sum_{r:K\to\{0,1\}}\ \prod_{n\in N} W_n\bigl(x(v(n)),\,r(w(n))\bigr)$$

For a square matrix $M=(M_{ij})$ indexed by a finite set $A$, write $\mathrm{HC}(M)=\sum_\sigma\prod_{a\in A}M_{a,\sigma(a)}$, summing over the permutations $\sigma$ of $A$ that are a single cycle through all points of $A$.

**Proposition.** For every $S\ge 40\,|N|$ there is an $S\times S$ matrix $M$ over $R$, indexed by $\{0,\dots,S-1\}$, such that every entry of $M$ is $0$, $1$ or one of the values $W_n(x,r)$, and $\mathrm{HC}(M)$ is the grid sum.

The statement holds in every commutative ring, with no assumption on the characteristic.

## Depends on

None.

## Sources

- Anthropic, [Paper: Proposition prop:hc-grid, as `prop_hc_grid`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L16-L22): "In every commutative ring, the sum in the proposition on grids is HC_S of a matrix with entries 0, 1 and single values W_n, for every S ≥ 40|N|." The sum is that of the Lean statement, with `Hc.hcSum` the sum over permutations that are a cycle on all points of the product of the entries ([definition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Hc/Segments.lean#L22-L24)).
