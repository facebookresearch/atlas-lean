# A non-nilpotent one-sided automaton has an orbit that never shows its spreading state

Let $F$ be a one-sided [cellular automaton](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) on $A^{\mathbb N}$ whose neighborhood contains the cells $0$ and $1$, and let $s \in A$ be a *spreading* state of $F$: its local rule gives $s$ on every neighborhood pattern in which $s$ occurs. If $F$ is not nilpotent, then some $c \in A^{\mathbb N}$ satisfies $F^i(c)_j \ne s$ for all $i, j \in \mathbb N$. Here a one-sided automaton $F$ on $A^{\mathbb N}$ is *nilpotent* if some quiescent state $q$, one with $F(q^\omega) = q^\omega$ for the constant configuration $q^\omega$, has the property that every configuration $c$ satisfies $F^n(c) = q^\omega$ for some $n \in \mathbb N$.

## Expansion

A good expansion adds, from a settling source, a page for the first countability of $A^{\mathbb N}$ with the product topology, which the compactness step of the proof uses (p. 6).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md): $A^{\mathbb N}$ is compact.
- [Sequences in a compact set have convergent subsequences](../../../../Topology/topological-spaces/tendsto-subseq.md): convergent subsequences in $A^{\mathbb N}$.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Proposition 4 with its proof, and the definition of spreading states before it (pp. 5–6).
