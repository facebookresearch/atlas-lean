# Automorphism groups of uncountable sofic shifts have finitely generated subgroups with undecidable torsion problem

For every uncountable sofic subshift $X \subseteq A^{\mathbb{Z}}$, the automorphism group of $X$ contains a finitely generated subgroup in which no algorithm decides whether a given element has finite order.

Let $A$ be a finite alphabet and $\sigma$ the shift on $A^{\mathbb{Z}}$. A subshift $X \subseteq A^{\mathbb{Z}}$ is a closed $\sigma$-invariant subset; it is sofic if it is the image of a subshift of finite type under a continuous map commuting with the shifts. The automorphism group $\mathrm{Aut}(X)$ is the group of homeomorphisms $X \to X$ commuting with $\sigma$ (the reversible cellular automata on $X$). If $X$ is an uncountable sofic $\mathbb{Z}$-subshift, there is a finitely generated subgroup $G \le \mathrm{Aut}(X)$ whose torsion problem is undecidable: no algorithm decides, for a word over a finite generating set of $G$, whether it represents an element of finite order (Corollary 1.3 of the source).

## Depends on

- [Order problem and torsion problem of a finitely generated group](order-problem.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Full shift space](../../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md)
- [Unit shift](../../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/unit-shift.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on


- [The group of elementary Turing machines has undecidable torsion problem](../groups-of-reversible-turing-machines/torsion-problem-of-elementary-turing-machines.md)
- [Finiteness-preserving functions between groups](finiteness-preserving-group-function.md)
- [Finiteness-preserving functions transfer undecidable torsion](torsion-transfer-by-finiteness.md)

## Expansion

The linked elementary-machine theorem gives undecidability of torsion for $n\ge 2$ tape symbols, $k\ge 1$ states and dimension $d\ge 1$ (Theorem 1.2). Its reduction uses Kari and Ollinger’s undecidability of periodicity for complete reversible Turing machines: the proof simulates machines with varying alphabets and state sets by elementary machines on a fixed alphabet with one state, then passes to additional states and dimensions. Those simulation steps remain prerequisites, as does finite generation in dimension one (Theorem 1.1).

Definition 4.6 and Lemma 4.7 account for the transfer of undecidable torsion: the function is applied to the letters of each word before taking its product, and the singleton case gives an equivalence of finite orders without a homomorphism assumption. The remaining full-shift step is the conveyor-belt construction of the computable finiteness-preserving function on reversible machines (Lemma 4.8). Restricting it to the finitely generated one-dimensional elementary group and applying the transfer lemma gives a finitely generated subgroup of $\mathrm{Aut}(A^{\mathbb Z})$ with undecidable torsion for some finite alphabet $A$ with at least two symbols (Corollary 4.10).

The last prerequisite is Salo’s embedding, cited in Section 4.3 as Lemma 7 of reference [32]: for every finite alphabet $A$ and every uncountable sofic $\mathbb Z$-subshift $X$, $\mathrm{Aut}(A^{\mathbb Z})$ embeds in $\mathrm{Aut}(X)$. The embedding carries the finite generating set to one for the image subgroup and preserves finite order, yielding Corollary 1.3.

## Sources

- S. Barbieri, J. Kari and V. Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), article e176, https://doi.org/10.1017/fms.2025.10118 (corrigendum: article e186, https://doi.org/10.1017/fms.2025.10142); read in arXiv:2303.17270v1 (Theorem 1.2, Corollary 1.3, Definition 4.6, Lemmas 4.7 and 4.8 and Corollary 4.10 of arXiv:2303.17270v1).
