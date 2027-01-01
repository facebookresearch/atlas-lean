# No algorithm decides whether the second homology of a finitely presented group vanishes

**Theorem (Gordon, in the form given by Bridson and Miller).** There are a finite set $X$ and a recursive sequence $R_1, R_2, \ldots$ of finite subsets of the [free group](../../free-groups/free-group.md) on $X$ such that no algorithm [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given $i$, whether the [second homology](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md) $H_2(\Gamma_i, \mathbb Z)$ vanishes, where $\Gamma_i = \langle X \mid R_i \rangle$ is the [group given by the generators $X$ and the relations $R_i$](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md).

In particular, no algorithm decides, for a [finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $\Gamma$ given by a finite presentation, whether $H_2(\Gamma, \mathbb Z) = 0$.

## Remarks

The source's claims beyond the statement above. Bridson and Miller state, without proof, that the groups $\Gamma_i$ of Gordon's construction are perfect, that is, equal to their commutator subgroups, and that the sequence can be chosen so that each $\Gamma_i$ is either trivial or has $H_2(\Gamma_i, \mathbb Z) \cong \mathbb Z \oplus \mathbb Z/2\mathbb Z$, or isomorphic to any other finitely generated abelian group fixed in advance (§3, p. 11).

## Depends on

- [Group](../../group-basics/group.md)
- [The Schur multiplier of a group](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Free group](../../free-groups/free-group.md)
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for Gordon's construction of the presentations $\langle X \mid R_i \rangle$ and for the computation of the second homology of the groups they present.

## Sources

- M. R. Bridson and C. F. Miller III, *Structure and finiteness properties of subdirect products of groups*, Proceedings of the London Mathematical Society (3) 98(3) (2009) 631–651, doi:10.1112/plms/pdn039 (not read; unverified); read in arXiv:0708.4331v1: §3, the paragraph before Corollary 3.4, p. 11, which cites Gordon's paper and Miller's survey for the construction. <https://arxiv.org/abs/0708.4331v1>
- C. McA. Gordon, *Some embedding theorems and undecidability questions for groups*, in Combinatorial and Geometric Group Theory (Edinburgh, 1993), London Mathematical Society Lecture Note Series 204, Cambridge University Press, 1995, pp. 105–110 (not read; unverified).
- C. F. Miller III, *Decision problems for groups: survey and reflections*, in Algorithms and Classification in Combinatorial Group Theory, MSRI Publications 23, Springer, 1992, pp. 1–59 (not read; unverified).
