# Piecewise-affine mortality reduces to the lamplighter domino problem

An instance of the rational piecewise-affine mortality problem consists of rational affine maps $f_1,\ldots,f_n:\mathbb R^2\to\mathbb R^2$ and pairwise disjoint unit squares $U_1,\ldots,U_n$ with integer corners. It has an *immortal starting point* if there are $p_0,p_1,\ldots$ and indices $i_0,i_1,\ldots$ such that $p_k\in U_{i_k}$ and $p_{k+1}=f_{i_k}(p_k)$ for every $k$. Deciding whether such a point exists is undecidable.

**Theorem.** There is an effective transformation from each such mortality instance to a finite tileset on the lamplighter group $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ whose subshift of valid tilings is nonempty if and only if the instance has an immortal starting point. Hence the domino problem on $\mathcal L$ is undecidable.

The tiles realize unions of discrete hyperbolic planes inside $\mathcal L$. Values in $\mathbb R^2$ are stored as row averages (Beatty sequences), and the local rules force each row to be an affine image of its predecessor.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)

## Expansion

The source's reduction should be split into the lamplighter realization of the pentagonal hyperbolic-plane skeleton, the count/instruction/value/carry layers of the tetrahedral tiles, encoding vectors by Beatty averages, and the local affine-transition constraints. Kari's reduction from Turing-machine immortality to rational piecewise-affine mortality is a separate prerequisite.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Section 4 and the proof of Theorem 4.9.
- Jarkko Kari, "The tiling problem revisited", *Machines, Computations, and Universality 2007*, LNCS 4664, pp. 72–79 (mortality of rational piecewise-affine maps).
