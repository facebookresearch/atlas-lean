# Piecewise-affine mortality reduces to the lamplighter domino problem

An instance of the rational piecewise-affine mortality problem consists of rational affine maps $f_1,\ldots,f_n:\mathbb R^2\to\mathbb R^2$ and pairwise disjoint unit squares $U_1,\ldots,U_n$ with integer corners. It has an *immortal starting point* if there are $p_0,p_1,\ldots$ and indices $i_0,i_1,\ldots$ such that $p_k\in U_{i_k}$ and $p_{k+1}=f_{i_k}(p_k)$ for every $k$. Deciding whether such a point exists is undecidable.

**Theorem.** There is an effective transformation from each such mortality instance to a finite tileset on the lamplighter group $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$ whose subshift of valid tilings is nonempty if and only if the instance has an immortal starting point. Hence the domino problem on $\mathcal L$ is undecidable.

The tiles realize unions of discrete hyperbolic planes inside $\mathcal L$. Values in $\mathbb R^2$ are stored as row averages (Beatty sequences), and the local rules force each row to be an affine image of its predecessor.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Tetrahedral tilings of the lamplighter group](lamplighter-tetrahedral-tilings.md)
- [Count, instruction, value, and carry patterns for tetrahedral tiles](tetrahedral-tile-layer-patterns.md)
- [Local affine compatibility for tetrahedral tiles](tetrahedral-affine-compatibility.md)
- [Balanced sequences represent their slopes by interval averages](balanced-sequence-averages.md)

## Expansion

Identify the vertices and adjacencies that realize the pentagonal hyperbolic-plane skeleton in the lamplighter group, and specify how its rows are ordered. The four layer patterns are explicit; what remains is to justify how the instruction propagates across a height level, how the value and carry fields match along the skeleton, and what role the count layer plays in the mortality construction as distinct from its use for aperiodicity. Extend the scalar balanced-sequence representation to the vector labels on these rows. For the stated local affine equation, specify the effective finite value and carry alphabets and the constraints for the unit-square domains. Prove that valid tilings yield compatible row averages forming an immortal orbit, and conversely that an immortal orbit yields a valid tiling, accounting for the passage from a one-sided orbit if the tiling uses bi-infinite rows. Kari’s reduction from Turing-machine immortality to rational piecewise-affine mortality remains a separate proof prerequisite under the existing mortality page.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Section 4 and the proof of Theorem 4.9.
- Jarkko Kari, "The tiling problem revisited", *Machines, Computations, and Universality 2007*, LNCS 4664, pp. 72–79 (mortality of rational piecewise-affine maps).
