# Boundedness of the fixed-end energy regions

Let $N\ge1$ and $\alpha,\beta\in\mathbb R$ satisfy $\beta>0$ or $\alpha=\beta=0$. For each $E\in\mathbb R$ there is a finite $B\ge0$ such that every point $(q,p)$ of the fixed-end FPUT sublevel $K_E$ satisfies $|q_j|\le B$ and $|p_j|\le B$ for $1\le j\le N$.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)

## Proof depends on

- [Growth on a positive ray for a polynomial with nonnegative leading coefficient](polynomial-growth-on-the-positive-ray.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Expansion

For $\beta>0$ use the residual polynomial $P(r)=V(r)-r^2/2=\alpha r^3/3+\beta r^4/4$. Apply positive-ray growth to $P(r)$ and $P(-r)$, both of degree four with leading coefficient $\beta/4$. Find $R>0$ with $P(r)\ge0$ for $|r|\ge R$. Use continuity to obtain the minimum $m$ on $[-R,R]$ and verify $V(r)\ge r^2/2-C$ on the whole line with $C=\max(0,-m)$. For $\alpha=\beta=0$ take $C=0$ without invoking polynomial growth.

Sum the estimate over all $N+1$ bonds. Separate the empty case $E+(N+1)C<0$. Otherwise bound every momentum and bond difference by $\sqrt{2(E+(N+1)C)}$ in absolute value, then use the fixed left endpoint to bound each position by $N$ times this quantity.

## Sources

- [Mathlib, `Polynomial.tendsto_atTop_of_leadingCoeff_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Polynomial.lean#L69-L70). Growth of the residual polynomials $P(r)$ and $P(-r)$ for $\beta>0$.
- [Mathlib, `IsCompact.exists_isMinOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L255-L258). Attainment of the minimum on the remaining compact interval.
- T. Dauxois, M. Peyrard and S. Ruffo, [*The Fermi–Pasta–Ulam numerical experiment: history and pedagogical perspectives*](https://arxiv.org/pdf/nlin/0501053v2), European Journal of Physics 26 (2005), S3–S11; read in arXiv:nlin/0501053v2, whose numbering and pages are used: p. 1, (1), for the fixed-end geometry, not the quartic bound.
