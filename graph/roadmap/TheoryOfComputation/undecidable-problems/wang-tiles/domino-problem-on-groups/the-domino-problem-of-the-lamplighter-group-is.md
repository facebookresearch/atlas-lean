# The domino problem of the lamplighter group is undecidable

Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ be the lamplighter group. For a finite alphabet $C$, a subshift of finite type on $\mathcal L$ is specified by finitely many forbidden patterns on finite subsets of $\mathcal L$. The *domino problem* asks whether the specified subshift is nonempty.

**Theorem (Bartholdi and Salo).** The domino problem on $\mathcal L$ is undecidable (Theorem 4.9). More precisely, it is $\Pi^0_1$-complete under computable many-one reductions (Corollary 6.5, stated as Corollary D in the introduction).

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Piecewise-affine mortality reduces to the lamplighter domino problem](piecewise-affine-mortality-reduces-to-the-lamplighter-domino-problem.md)
- [Effective half-lamp systems admit lamplighter SFT covers](effective-half-lamp-systems-admit-lamplighter-sft-covers.md)
- [Nonemptiness of effective half-lamp subshifts is $\Pi^0_1$-complete](nonemptiness-of-effective-half-lamp-subshifts-is-pi01-complete.md)

## Informally uses

- [Wang towers are encoded by lamplighter sofic shifts](wang-towers-are-encoded-by-lamplighter-sofic-shifts.md)

## Remarks

The [Wang-tower construction](wang-towers-are-encoded-by-lamplighter-sofic-shifts.md) supplies the source's second proof: “We note that this already proves Corollary D: indeed, it is undecidable, given a Wang tileset, whether it tiles arbitrarily large squares” (Remark 5.2).

The source's claims beyond the statement above. “There exists a strongly aperiodic tileset consisting of 1488 tetrahedra” (Theorem 4.8). “There exists on $\mathcal L$ … an SFT with entropy $\eta$ for every $\Pi^0_1$ nonnegative real number $\eta$” (Corollary E(4)).

The previously known seeded tiling result is recorded on [the seeded tiling problem on the lamplighter group](seeded-tiling-problem-on-the-lamplighter-group.md).

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Theorems 4.8 and 4.9, Definition 5.1 and Remark 5.2, Theorem 6.1, Corollary 6.5, Corollaries D and E, and the abstract.
