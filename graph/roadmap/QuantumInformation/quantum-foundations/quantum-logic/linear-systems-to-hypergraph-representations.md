# Quantum solutions of linear systems correspond to quantum representations of hypergraphs

There is an algorithm computing, for every linear system $Mx = b$ over $\mathbb{Z}_2$ in variables $x_1, \dots, x_n$ with $M \in \mathbb{Z}_2^{m \times n}$ and $b \in \mathbb{Z}_2^m$ for nonnegative integers $m$ and $n$, a hypergraph $H = (V, E)$ with $V$ finite, $E \subseteq 2^V$ and $\bigcup E = V$, such that quantum solutions of $Mx = b$ are in bijective correspondence with quantum representations of $H$.

A quantum solution on a [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal{H}$ with $\dim(\mathcal{H}) > 0$ is a family of [bounded](../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md) self-adjoint operators $A_1, \dots, A_n$ on $\mathcal{H}$ such that $A_i^2 = I$ for all $i$, where $I$ is the identity operator; $A_i$ commutes with $A_j$ whenever $x_i$ and $x_j$ appear in a common equation, that is, $i, j \in N(r)$ for some $r$ with $N(r) = \{i : M_{r,i} = 1\}$; and for each equation $r$, with $\sum_{i \in N(r)} x_i = b_r$, the operators satisfy $\prod_{i \in N(r)} A_i = (-1)^{b_r} I$, the order being irrelevant by commutativity.

A quantum representation of $H$ is a Hilbert space $\mathcal{H}$ with $\dim(\mathcal{H}) > 0$ together with [orthogonal projections](../gleason-s-theorem/is-orth-proj.md) $P_v$, $v \in V$, on $\mathcal{H}$ such that $\sum_{v \in e} P_v = I$ for every $e \in E$.

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md)
- [Orthogonal projection](../gleason-s-theorem/is-orth-proj.md)

## Proof depends on

None.

## Expansion

- Prove that orthogonal projections $P_1, \dots, P_k$ on a Hilbert space with $P_1 + \dots + P_k = I$ satisfy $P_i P_j = 0$ for all $i \ne j$ (stated without proof in Fritz, Fact 9).

## Sources

- T. Fritz, "Quantum logic is undecidable", *Archive for Mathematical Logic* 60(3–4):329–341, 2021, doi:[10.1007/s00153-020-00749-0](https://doi.org/10.1007/s00153-020-00749-0). Numbering of the version read, arXiv:1607.05870v5: Lemma 10, Sections 2 and 3.
