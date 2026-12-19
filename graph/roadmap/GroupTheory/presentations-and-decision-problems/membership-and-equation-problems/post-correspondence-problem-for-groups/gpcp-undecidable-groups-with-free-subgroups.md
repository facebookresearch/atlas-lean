# The generalized Post correspondence problem is undecidable in every group containing a non-abelian free subgroup

For every finitely generated group $G$ that contains a non-abelian free subgroup, in particular every non-abelian free group of finite rank, the generalized Post correspondence problem $\mathrm{GPCP}(G)$ is undecidable.

If a finitely generated group $G$ contains a non-abelian free subgroup, then $\mathrm{GPCP}(G)$ is undecidable (Corollary 4.7 of the source).

The case of a non-abelian free group $F$ of finite rank is Corollary 4.2, and for a free group $F_n$ of rank $n \ge 32$ already $\mathrm{GPCP}_n(F_n)$, the problem with at most $n$ pairs, is undecidable (Corollary 4.3). Consequently $\mathrm{GPCP}$ is undecidable for non-elementary hyperbolic groups, non-abelian right-angled Artin groups, braid groups $B_n$ with $n \ge 3$, and non-virtually-solvable linear groups.

## Depends on

- [Generalized Post correspondence problem for a group](generalized-post-correspondence-problem-for-a-group.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../word-problem-for-groups/novikov-unsolvable.md)
- [The hereditary word problem of a finitely generated group reduces in polynomial time to its generalized Post correspondence problem](hereditary-word-problem-reduces-to-gpcp.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)

## Expansion

- Prove that for every $n \ge 2$ there is a [finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md) with $n$ generators whose word problem is undecidable (used without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Corollary 4.2, citing Miller, *Decision problems for groups: survey and reflections*, 1992).
- Prove that for a free group $F$ of rank $n \ge 2$ the word problem of every finitely presented group with $n$ generators reduces to $\mathrm{HWP}(F)$ (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Corollary 4.2).
- Prove that there is a finitely presented group with $4$ generators and $12$ relators whose word problem is undecidable (used without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, Section 4, citing Borisov, *Simple examples of groups with unsolvable word problem*, 1969).
- Prove that for Borisov's presentation the instance of $\mathrm{GPCP}$ built in the reduction from the hereditary word problem has $2 \cdot 4 + 2 \cdot 12 = 32$ pairs (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Corollary 4.3).
- Prove that decidability of $\mathrm{GPCP}$ in a finitely generated group is inherited by its finitely generated subgroups (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, Section 4, before Corollary 4.7).

## Sources

- A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups", Journal of Group Theory 17 (2014), no. 6, 991–1008, https://doi.org/10.1515/jgth-2014-0022; read in arXiv:1310.5246v2 (Proposition 4.1 and Corollaries 4.2, 4.3 and 4.7 of arXiv:1310.5246v2).
- arXiv:1310.5246v2 (2013), read; published as A. Myasnikov, A. Nikolaev and A. Ushakov, *The Post correspondence problem in groups*, Journal of Group Theory 17(6) (2014), 991–1008. The step locators follow the arXiv version.
