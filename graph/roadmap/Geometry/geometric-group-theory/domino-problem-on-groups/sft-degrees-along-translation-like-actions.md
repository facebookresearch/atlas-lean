# Transfer of finite-type degrees along a translation-like action

Let $H$ be finitely presented and $G$ finitely generated. Suppose $H$ acts on the right on the set $G$, freely and with bounded displacement: for each generator $s$ of $H$, the set of elements $g^{-1}(g*s)$ for $g\in G$ is finite.

For each $a\in M_{\mathrm{SFT}}(H)$ there exists $b\in M_{\mathrm{SFT}}(G)$ with $a\leq_M b$. If $G$ is recursively presented and the action is computable with decidable orbit membership, one may take $b=a$. Here input words for $g,h$ must give an output word for $g*h$, and there must be a test on two words in the generators of $G$ for belonging to one $H$-orbit.

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md): write the right action $g*h$ as the left action $h\cdot g=g*h^{-1}$ on the underlying set of $G$.
- [Equivalence of points under a group action](../../../GroupTheory/permutation-groups/group-actions/orbits-stabilizers-and-blocks/the-orbit-equivalence-relation/same-orbit.md): test whether the two input words represent points in the same orbit of this left action.
- [Medvedev spectrum of finite-type subshifts](sft-medvedev-spectrum.md)
- [Recursively presented group](../../../GroupTheory/orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Encode the bounded generator steps by a finite alphabet. Separate the relator constraints from the condition that the colors seen along each orbit lie in the given $H$-SFT. Establish nonemptiness using a free action, then the reduction by reading one orbit. For the reverse reduction use computable orbit representatives and the chosen action.

## Sources

- S. Barbieri and N. Carrasco-Vargas, [*Medvedev degrees of subshifts on groups*](https://arxiv.org/abs/2406.12777v2), Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, §4.3, pp. 10–12, Definitions 4.10, 4.11 and 4.13, Propositions 4.12 and 4.14, and Corollary 4.15 (SFT case).
