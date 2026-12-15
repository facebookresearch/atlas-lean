# Existence of a quantum representation of a hypergraph is undecidable

No algorithm [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a hypergraph $H = (V, E)$ with $V$ finite, $E \subseteq 2^V$ and $\bigcup E = V$, whether $H$ has a quantum representation, that is, a [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal{H}$ with $\dim(\mathcal{H}) > 0$ together with [orthogonal projections](../gleason-s-theorem/is-orth-proj.md) $P_v$, $v \in V$, on $\mathcal{H}$ such that $\sum_{v \in e} P_v = I$ for every $e \in E$, where $I$ is the identity operator.

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthogonal projection](../gleason-s-theorem/is-orth-proj.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantum solutions of linear systems correspond to quantum representations of hypergraphs](linear-systems-to-hypergraph-representations.md)

## Expansion

- Prove that no algorithm decides, given a linear system $Mx = b$ over $\mathbb{Z}_2$ with $M \in \mathbb{Z}_2^{m \times n}$ and $b \in \mathbb{Z}_2^m$, whether there are a Hilbert space $\mathcal{H}$ with $\dim(\mathcal{H}) > 0$ and bounded self-adjoint operators $A_1, \dots, A_n$ on $\mathcal{H}$ with $A_i^2 = I$ for all $i$, $A_i A_j = A_j A_i$ whenever $M_{r,i} = M_{r,j} = 1$ for some $r$, and $\prod_{i : M_{r,i} = 1} A_i = (-1)^{b_r} I$ for every $r$ (stated without proof in Fritz, Theorem 6, citing Slofstra).

## Sources

- T. Fritz, "Quantum logic is undecidable", *Archive for Mathematical Logic* 60(3–4):329–341, 2021, doi:[10.1007/s00153-020-00749-0](https://doi.org/10.1007/s00153-020-00749-0). Numbering of the version read, arXiv:1607.05870v5: Corollary 11, Theorem 6.
