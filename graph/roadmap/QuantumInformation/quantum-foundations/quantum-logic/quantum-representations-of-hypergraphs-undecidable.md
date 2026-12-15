# Existence of a quantum representation of a hypergraph is undecidable

No algorithm decides, given a hypergraph $H = (V, E)$ with $V$ finite, $E \subseteq 2^V$ and $\bigcup E = V$, whether $H$ has a quantum representation, that is, a Hilbert space $\mathcal{H}$ with $\dim(\mathcal{H}) > 0$ together with [orthogonal projections](../gleason-s-theorem/is-orth-proj.md) $P_v$, $v \in V$, on $\mathcal{H}$ such that $\sum_{v \in e} P_v = I$ for every $e \in E$, where $I$ is the identity operator.

## Depends on

- [Orthogonal projection](../gleason-s-theorem/is-orth-proj.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantum solutions of linear systems correspond to quantum representations of hypergraphs](linear-systems-to-hypergraph-representations.md)

## Expansion

- Prove that no algorithm decides whether a linear system over $\mathbb{Z}_2$ has a quantum solution on a nonzero Hilbert space (used without proof in Fritz, Theorem 6, citing Slofstra).

## Sources

- T. Fritz, "Quantum logic is undecidable", *Archive for Mathematical Logic* 60(3–4):329–341, 2021, doi:[10.1007/s00153-020-00749-0](https://doi.org/10.1007/s00153-020-00749-0). Numbering of the version read, arXiv:1607.05870v5: Corollary 11 (inverse sandwich conjecture), Theorem 6 (Slofstra's undecidability of $J = 1$).
