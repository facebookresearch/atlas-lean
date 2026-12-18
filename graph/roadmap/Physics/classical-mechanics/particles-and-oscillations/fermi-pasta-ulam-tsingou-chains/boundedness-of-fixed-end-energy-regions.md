# Boundedness of the fixed-end energy regions

Let $N\ge1$ and $\alpha,\beta\in\mathbb R$ satisfy $\beta>0$ or $\alpha=\beta=0$. For each $E\in\mathbb R$ there is a finite $B\ge0$ such that every point $(q,p)$ of the fixed-end FPUT sublevel $K_E$ satisfies $|q_j|\le B$ and $|p_j|\le B$ for $1\le j\le N$.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)

## Proof depends on

- [Growth on a positive ray for a polynomial with nonnegative leading coefficient](polynomial-growth-on-the-positive-ray.md)

## Expansion

Isolate the uniform lower estimate $V(r)\ge r^2/2-C$ with $C\ge0$ independent of $r$, keeping the harmonic case separate. Bound each momentum and each bond difference on $K_E$ using the sum of squares. Control each position from the bond differences and the fixed left endpoint. Allow the energy region to be empty.

## Sources

- [Mathlib, `Polynomial.tendsto_atTop_of_leadingCoeff_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Polynomial.lean#L69-L70). Growth on the positive ray for the polynomials $V(r)$ and $V(-r)$.
- T. Dauxois, M. Peyrard and S. Ruffo, [*The Fermi–Pasta–Ulam numerical experiment: history and pedagogical perspectives*](https://arxiv.org/pdf/nlin/0501053v2), European Journal of Physics 26 (2005), S3–S11; read in arXiv:nlin/0501053v2, whose numbering and pages are used: p. 1, (1), for the fixed-end geometry, not the quartic bound.
