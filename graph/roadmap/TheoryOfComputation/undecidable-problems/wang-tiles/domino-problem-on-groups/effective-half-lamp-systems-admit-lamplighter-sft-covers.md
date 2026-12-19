# Effective half-lamp systems admit lamplighter SFT covers

Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$, let $\mathcal S=(\mathbb Z/2)^{(\mathbb Z+1/2)}$ be its lamp subgroup, and decompose $\mathcal S=\mathcal H\times\mathcal V$ into lamps at negative and positive half-integers. Write $\eta:\mathcal S\to\mathcal H$ for projection and $\iota:\mathcal S\hookrightarrow\mathcal L$ for inclusion. If $X$ is an effective dynamical system over $\mathcal H$, let $\eta^*(X)$ be its pullback to $\mathcal S$ and $\iota_*(\eta^*(X))$ its induction to $\mathcal L$.

**Theorem (Bartholdi and Salo, Theorem 6.1 / Theorem C).** Every effective $\mathcal H$-system $X$ gives an induced $\mathcal L$-system $\iota_*\eta^*(X)$ with an SFT cover. The covering SFT and block map are effectively computable from $X$. If $X$ is a subshift, $\iota_*\eta^*(X)$ is therefore a sofic $\mathcal L$-subshift, and its SFT cover can be chosen with the same entropy as $X$. Moreover, after taking the product with the lamp action, the constructed system is almost $(\mathbb Z/3)^2$-to-$1$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Wang towers are encoded by lamplighter sofic shifts](wang-towers-are-encoded-by-lamplighter-sofic-shifts.md)
- [The lamplighter tree SFT has zero entropy](lamplighter-tree-sft-has-zero-entropy.md)
- [The lamplighter tree SFT covers the lamp action nine-to-one](lamplighter-tree-sft-covers-the-lamp-action-nine-to-one.md)

## Expansion


The tree SFT is specified by a local tetrahedron rule. Its zero entropy and exact nine-to-one factor onto the lamp action account for the entropy and fiber-size contributions of the scaffold in Theorem 6.1. The remaining steps are to unpack effective half-lamp systems and pullback and induction, explain the fixed-point Wang-tile simulation and its verification of the enumerated forbidden patterns, and show how the Toeplitz layer stores Cantor-space data for general effective systems. The proof must then assemble the effective cover and block map and explain why the cover over the product with the tree SFT is almost everywhere one-to-one.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, Theorem C, Sections 5.1–5.2, Proposition 5.14, and Theorem 6.1.
