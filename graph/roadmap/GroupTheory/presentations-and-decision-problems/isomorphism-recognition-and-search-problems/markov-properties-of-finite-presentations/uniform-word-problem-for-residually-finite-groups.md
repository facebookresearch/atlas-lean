# Uniform word problem for finitely presented residually finite groups

Fix an effective encoding of pairs $(P,w)$, where $P=\langle A\mid R\rangle$ is a finite presentation with generator set $A$ and relator set $R$, and $w$ is a word in the generators and their inverses. Write $G_P$ for the group presented by $P$. The sets $A$ and $R$ and the word $w$ may be empty.

A group $G$ is residually finite if, for each nonidentity element $g$ of $G$, there is a homomorphism from $G$ to a finite group that sends $g$ to a nonidentity element. There is a single Turing machine that halts on every pair $(P,w)$ for which $G_P$ is residually finite and returns yes exactly when $w$ represents the identity of $G_P$, and no otherwise. No termination or correctness condition is imposed when $G_P$ is not residually finite.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](../../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [Free groups of finite rank have solvable word problem](../../../free-groups/reduced-words-and-normal-forms/word-problem-for-free-groups.md), for deciding equality in the free group

## Sources

- Matthias Aschenbrenner, Stefan Friedl and Henry Wilton, "Decision problems for 3-manifolds and their fundamental groups", arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2>, Definition 1.2(1) and §4.1, Lemma 4.3.
