# The domino problem of the lamplighter group is undecidable

Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ be the lamplighter group. For the [domino problem of a finitely generated group](../../../../Geometry/geometric-group-theory/domino-problem-on-groups/domino-problem-of-a-group.md), write $\operatorname{NDP}(\mathcal L)$ for the set of finite pattern-coding instances whose associated subshift is nonempty; this is the complement of $\operatorname{DP}(\mathcal L)$.

**Theorem (Bartholdi and Salo).** The set $\operatorname{NDP}(\mathcal L)$ is $\Pi^0_1$-complete under computable many-one reductions (Corollary 6.5, stated as Corollary D in the introduction). Equivalently, $\operatorname{DP}(\mathcal L)$ is $\Sigma^0_1$-complete and therefore undecidable (Theorem 4.9).

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Domino problem of a finitely generated group](../../../../Geometry/geometric-group-theory/domino-problem-on-groups/domino-problem-of-a-group.md)
- [The arithmetical class $\Pi_n$](../../../models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Piecewise-affine mortality reduces to the lamplighter domino problem](piecewise-affine-mortality-reduces-to-the-lamplighter-domino-problem.md)
- [Effective half-lamp systems admit lamplighter SFT covers](effective-half-lamp-systems-admit-lamplighter-sft-covers.md)
- [Nonemptiness of effective half-lamp subshifts is $\Pi^0_1$-complete](nonemptiness-of-effective-half-lamp-subshifts-is-pi01-complete.md)

## Informally uses

- [Wang towers are encoded by lamplighter sofic shifts](wang-towers-are-encoded-by-lamplighter-sofic-shifts.md)

## Remarks

The source's claims beyond the statement above. “We note that this already proves Corollary D: indeed, it is undecidable, given a Wang tileset, whether it tiles arbitrarily large squares” (Remark 5.2), as recorded by the [Wang-tower construction](wang-towers-are-encoded-by-lamplighter-sofic-shifts.md). “There exists a strongly aperiodic tileset consisting of 1488 tetrahedra” (Theorem 4.8). “There exists on $\mathcal L$ … an SFT with entropy $\eta$ for every $\Pi^0_1$ nonnegative real number $\eta$” (Corollary E(4)).

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Theorems 4.8 and 4.9, Definition 5.1 and Remark 5.2, Theorem 6.1, Corollary 6.5, Corollaries D and E, and the abstract.
