# Every infinite finitely generated branch group has an SFT with no computable configuration

Let $G$ be an infinite finitely generated branch group. There is a nonempty subshift of finite type $X$ on $G$ with $m(X)>_M0_M$: no configuration in $X$ is computable on words in the generators. The domino problem of $G$ is undecidable.

If $G$ is recursively presented, some nonempty subshift of finite type attains the greatest $\Pi^0_1$ Medvedev degree. If $G$ has solvable word problem, $M_{\mathrm{SFT}}(G)$ consists of all $\Pi^0_1$ Medvedev degrees and no others.

## Depends on

- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Branch group](../branch-and-thompson-groups/maximal-subgroups-of-branch-groups/is-branch-group-2.md)
- [Medvedev spectrum of finite-type subshifts](sft-medvedev-spectrum.md)
- [Domino problem of a finitely generated group](domino-problem-of-a-group.md)
- [Recursively presented group](../../../GroupTheory/orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md)
- [Solvable word problem](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [The greatest degree of a nonempty effectively closed class](greatest-effectively-closed-degree.md)

## Proof depends on

- [Degree zero and computable configurations](degree-zero-and-computable-configurations.md): interpret nonzero degree in terms of computability on words.
- [A branch group is commensurable with a product of infinite groups](branch-groups-and-direct-products.md): choose a commensurable product, keeping the word problem hypothesis when available.
- [Finite-type degrees on products of two infinite groups](sft-degrees-on-direct-products.md): use the lower bound without assuming that the factors are recursively presented. Use the whole spectrum in the solvable case.
- [Commensurable groups have the same finite-type degrees](commensurability-of-sft-spectra.md): transport the spectrum to the branch group.
- [Recursive presentations bound the degrees of finite-type subshifts](sft-degrees-on-recursively-presented-groups.md): when the branch group itself is recursively presented, bound its degrees from above.
- [A nonzero finite-type degree implies domino undecidability](nonzero-sft-degree-obstructs-domino-decidability.md): apply the general implication to the nonempty subshift.

## Remarks

The source's claims beyond the statement above.

Bartholdi and Salo (p. 1463, after Theorem 1.4) also give an undecidability criterion in terms of subgroups: a finitely generated group containing a direct product of two infinite finitely generated groups has undecidable tiling problem. They mention the first Grigorchuk group as a branch group to which it applies.

## Sources

- S. Barbieri and N. Carrasco-Vargas, [*Medvedev degrees of subshifts on groups*](https://arxiv.org/abs/2406.12777v2), Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, introduction, p. 1 (zero degree and computable configurations), Corollaries 5.7 and 5.9, p. 18, and Proposition 6.6, p. 22.
- L. Bartholdi and V. Salo, [*Simulations and the lamplighter group*](https://ems.press/content/serial-article-files/30171), Groups, Geometry, and Dynamics 16 (2022), no. 4, pp. 1461–1514, p. 1463, paragraph following Theorem 1.4 (the tiling criterion in the remarks).
