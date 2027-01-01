# Simmons-Su consensus halving

For any $n$ absolutely continuous measures on an interval, a consensus halving with at most $n$ cuts exists by the Borsuk-Ulam theorem, and Tucker's lemma gives a combinatorial procedure that finds approximate consensus halvings.

**Setting.** As in [Consensus halving](consensus-halving-division.md): $\mu_1,\dots,\mu_n$, $n\ge 1$, are finite Borel measures on $[0,1]$, each absolutely continuous with respect to Lebesgue measure.

**Theorem (Simmons and Su 2003).**

1. There is a consensus halving for $\mu_1,\dots,\mu_n$ with at most $n$ cuts.
2. For every $\varepsilon>0$, a constructive procedure based on Tucker's lemma finds an $\varepsilon$-consensus halving with at most $n$ cuts.

**Conventions.** The bound $n$ is optimal in general: for nonzero measures concentrated on $n$ disjoint intervals, one on each, every interval must contain a cut. A zero measure needs none.

## Expansion

- Parametrize divisions by $S^n=\{x\in\mathbb{R}^{n+1}:\sum_{r=0}^{n}x_r^2=1\}$: consecutive intervals of lengths $x_0^2,\dots,x_n^2$, the $r$-th labeled by the sign of $x_r$.
- The map $f:S^n\to\mathbb{R}^n$, $f_j(x)=\mu_j(A^{+}(x))-\mu_j(A^{-}(x))$, is continuous by absolute continuity and odd, since $-x$ swaps the labels.
- By Borsuk-Ulam, $f$ vanishes somewhere, giving a consensus halving with at most $n$ cuts.
- For the approximate version, label each vertex of a fine antipodally symmetric triangulation that is not an $\varepsilon$-halving by $\pm j$ for a coordinate with $|f_j|>\varepsilon$, choosing the coordinate so that antipodal vertices get opposite labels; Tucker's lemma forces a complementary edge, impossible on a fine mesh by uniform continuity, so the search finds an $\varepsilon$-halving vertex.

## Depends on

- [Consensus halving](consensus-halving-division.md)

## Proof depends on

- [Consensus halving](consensus-halving-division.md)

## Sources

- F. W. Simmons, F. E. Su, Consensus-halving via theorems of Borsuk-Ulam and Tucker, Mathematical Social Sciences 45 (2003), 15–25: [doi:10.1016/s0165-4896(02)00087-2](https://doi.org/10.1016/s0165-4896(02)00087-2).
