# The Hamiltonian cycle polynomial is complete for grid sums

Let $N$, $V$ and $Q$ be finite sets, let $v:N\to V$ and $w:N\to Q$ be surjections, let $R$ be a commutative ring, and let $W_n(x,r)\in R$ for $n\in N$ and $x,r\in\{0,1\}$. The *grid sum* is

$$\sum_{x:V\to\{0,1\}}\ \sum_{r:Q\to\{0,1\}}\ \prod_{n\in N} W_n\bigl(x(v(n)),\,r(w(n))\bigr)$$

For a square matrix $M=(M_{ij})$ indexed by a finite set $A$, write $\mathrm{HC}(M)=\sum_\sigma\prod_{a\in A}M_{a,\sigma(a)}$, summing over the permutations $\sigma$ of $A$ that are a single cycle through all points of $A$. Here, as in the Lean statement, the identity permutation of a set with at most one point counts as a single cycle through all its points, so that $\mathrm{HC}$ of the $0\times0$ matrix is $1$ and $\mathrm{HC}$ of a $1\times1$ matrix is its single entry.

**Proposition.** For every $S\ge 40\,|N|$ there is an $S\times S$ matrix $M$ over $R$, indexed by $\{0,\dots,S-1\}$, such that every entry of $M$ is $0$, $1$ or one of the values $W_n(x,r)$, and $\mathrm{HC}(M)$ is the grid sum.

The statement holds in every commutative ring, with no assumption on the characteristic.

A family $(G_S)_S$ of polynomials, $G_S$ in $S^2$ variables over a field $F$, is *complete for grid sums with blow-up $\kappa$* if the following holds. Let a grid sum be given over a polynomial ring $F[y_i]$ with each weight $W_n(x,r)$ affine in one variable $y_{o(w(n))}$ that depends only on $w(n)$, or constant. Then for every $S\ge\kappa\,|N|$ the grid sum is $G_S$ evaluated at an $S\times S$ matrix of entries each affine in one variable. For every field $F$ the proposition gives this for the Hamiltonian cycle polynomial, with $\kappa=40$: the entries $0$, $1$ and single values $W_n(x,r)$ are affine.

## Depends on

None.

## Proof depends on

None.

## Sources

- Anthropic, [Paper: Proposition prop:hc-grid, as `prop_hc_grid`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L16-L22): "In every commutative ring, the sum in the proposition on grids is HC_S of a matrix with entries 0, 1 and single values W_n, for every S ≥ 40|N|." The sum is that of the Lean statement, with `Hc.hcSum` the sum over permutations that are a cycle on all points of the product of the entries ([definition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Hc/Segments.lean#L22-L24)).

- Anthropic, the definition of completeness for grid sums with blow-up $\kappa$ as `GridComplete` ([Nc/Rate/Defs.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Rate/Defs.lean#L36-L45)) and its affine form for the Hamiltonian cycle polynomial, with $\kappa=40$, as `gridComplete_hc` ([HcGrid.lean L62-L67](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L62-L67)).

- Why the statement is settled: the Lean proof of `Solution.mainTheorem` ([Solution.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Solution.lean)), checked by the repository's [comparator.json](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/comparator.json) with [PrintAxioms.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/scripts/PrintAxioms.lean) and the [comparator-check.sh](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/.github/scripts/comparator-check.sh) script, which name only `mainTheorem`, `mainTheoremApprox`, `separation`, `separationClosure` and `permanent_over_real`. The statement is `prop_hc_grid`, used by `gridComplete_hc` ([HcGrid.lean L62-L67](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/HcGrid.lean#L62-L67)), which is used by `flat_rate_hc` and `contracting_hc` ([Fields.lean L50-L61](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L50-L61)), which are used by `thm_allfields`, which is used by `Solution.mainTheorem`. The repository's `paper.pdf` does not settle it: it is an unrefereed preprint whose proof, according to the [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md), no human mathematician has checked; the Lean proof is what settles the statement.
