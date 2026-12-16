# Quasi-identities of Hilbert lattices are undecidable

No algorithm decides which implications between equations of the form $P_1 \lor \cdots \lor P_k = 1$ and orthogonality relations $P \perp Q$ force a Hilbert space to be zero. So the quasi-identities of the lattices of closed subspaces of complex Hilbert spaces, in the signature $(\lor, \perp, 0, 1)$, are undecidable.

**Hilbert lattices.** For a complex Hilbert space $\mathcal{H}$, let $\mathrm{Cl}(\mathcal{H})$ be the lattice of closed subspaces of $\mathcal{H}$, equivalently of [orthogonal projections](../gleason-s-theorem/is-orth-proj.md) on $\mathcal{H}$. Here $P \lor Q$ is the closed span of $P \cup Q$, $P \perp Q$ means that $P$ and $Q$ are orthogonal, $0$ is the zero subspace and $1 = \mathcal{H}$.

**Theorem (Fritz).** There is no algorithm that decides whether a sentence of the form

$$
\forall P_1, \dots, P_n\ \bigl[(E_1 \wedge E_2 \wedge \cdots \wedge E_k) \Rightarrow (0 = 1)\bigr]
$$

holds in $\mathrm{Cl}(\mathcal{H})$ for every complex Hilbert space $\mathcal{H}$, where the variables range over $\mathrm{Cl}(\mathcal{H})$ and each $E_i$ is either an equation $P_{i_1} \lor \cdots \lor P_{i_m} = 1$ or an orthogonality relation $P_{i_1} \perp P_{i_2}$ between two variables.

Equivalently, no algorithm decides whether finitely many such conditions can be satisfied simultaneously by closed subspaces of some nonzero Hilbert space, a quantum analogue of Boolean satisfiability. The source shows that a satisfiable instance can always be satisfied in an infinite-dimensional separable Hilbert space. For example, three pairwise orthogonal subspaces of which any two span $\mathcal{H}$ exist only in the zero space, so that sentence holds.

## Depends on

- [Orthogonal projection](../gleason-s-theorem/is-orth-proj.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Existence of a perfect commuting-operator strategy for a linear system game is undecidable](../tsirelson-problem-and-connes-embedding/perfect-commuting-operator-play-is-undecidable.md)
- [Whether a free hypergraph C*-algebra is zero is undecidable](../../../Analysis/operator-algebras/traces-finiteness-and-regularity/free-hypergraph-c-star-algebras/nontriviality-of-free-hypergraph-c-star-algebras.md): equivalently, no algorithm decides whether a finite hypergraph has a quantum representation on a nonzero Hilbert space

## Expansion

- Prove that orthogonal projections $P_1, \dots, P_k$ on a Hilbert space satisfy $P_1 + \dots + P_k = I$ if and only if they are pairwise orthogonal and $P_1 \lor \dots \lor P_k = 1$ (stated without proof in Fritz, 2021, Section 4).

## Sources

- T. Fritz, "Quantum logic is undecidable", *Archive for Mathematical Logic* 60(3–4):329–341, 2021, doi:[10.1007/s00153-020-00749-0](https://doi.org/10.1007/s00153-020-00749-0). Numbering of the version read, arXiv:1607.05870v5: Theorem 1, the two remarks and Example 4 that follow it, Theorem 6 (Slofstra's undecidability of $J = 1$), Lemma 10, Corollary 11 (inverse sandwich conjecture), Corollary 13, Theorem 14 and Lemma 15.
