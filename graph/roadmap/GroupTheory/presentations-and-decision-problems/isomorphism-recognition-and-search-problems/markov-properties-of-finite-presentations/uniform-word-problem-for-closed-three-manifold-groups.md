# Uniform word problem for closed 3-manifold groups

Fix an effective encoding of pairs $(P,w)$, where $P=\langle A\mid R\rangle$ is a finite presentation with generator set $A$ and relator set $R$, and $w$ is a word in the generators and their inverses. Write $G_P$ for the group presented by $P$. Empty generator sets, relator sets and words are allowed.

There is a single Turing machine that halts on every such pair for which $G_P\cong\pi_1(M,m)$ for some nonempty compact connected topological $3$-manifold $M$ without boundary and some basepoint $m\in M$. On these inputs it returns yes if $w$ represents the identity of $G_P$, and no otherwise. The input contains no manifold or basepoint, and the machine has no required behavior on pairs outside this promise. The manifold need not be orientable.

## Depends on

- [Group](../../../group-basics/group.md)
- [Closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Residual finiteness of closed 3-manifold groups](residual-finiteness-of-closed-three-manifold-groups.md)
- [Uniform word problem for finitely presented residually finite groups](uniform-word-problem-for-residually-finite-groups.md)

## Sources

- Matthias Aschenbrenner, Stefan Friedl and Henry Wilton, "Decision problems for 3-manifolds and their fundamental groups", arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2>, Definition 1.2(1) and §4.1, Theorem 4.1, restricted to closed manifolds.
