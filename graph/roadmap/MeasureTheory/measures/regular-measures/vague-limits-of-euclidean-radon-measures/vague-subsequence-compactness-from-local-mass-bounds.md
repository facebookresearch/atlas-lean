# Vague subsequence compactness from local mass bounds

Let $(\mu_j)_{j\ge1}$ be a sequence of positive Radon measures on $\mathbb R^n$. Suppose each compact set $K\subseteq\mathbb R^n$ has a bound of its own:

$$
\sup_{j\ge1}\mu_j(K)<\infty.
$$

There are strictly increasing indices $j_1<j_2<\cdots$ and a positive Radon measure $\mu$ on $\mathbb R^n$ such that

$$
\lim_{k\to\infty}\int f\,d\mu_{j_k}=\int f\,d\mu\qquad(f\in C_c(\mathbb R^n)).
$$

The same subsequence works for every real continuous test of compact support.

## Depends on

- [Vague convergence on compactly supported tests](vague-convergence-on-compactly-supported-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Sequences in a compact set have convergent subsequences](../../../../Topology/topological-spaces/tendsto-subseq.md): in the bounded-total-mass step, extract subsequences of the real test integrals inside compact intervals.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): each ball in the exhaustion lies in a compact closed ball and hence has uniformly bounded mass.

## Expansion

Supply the diagonal extraction on a countable dense set of tests, positive Riesz representation, and compatibility on ball interiors for the exhaustion in Theorem 5.15 (pp. 133–135).

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.3, Theorem 5.15, pp. 133–135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=136); [§5.2, Theorem 5.9, pp. 129–131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132) for the representation of a positive functional on compactly supported continuous functions.
