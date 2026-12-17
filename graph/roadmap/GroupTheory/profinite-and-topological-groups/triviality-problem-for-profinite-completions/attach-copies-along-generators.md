# Presentation obtained by attaching a copy along each generator

Write $\langle S\mid U\rangle$ for the presentation with generator symbols $S$ and relator words $U$ in those symbols and their formal inverses: it presents the quotient of the free group on $S$ by the smallest normal subgroup containing $U$. Let $\langle X\mid R\rangle$ be a finite presentation with $X=\{x_1,\ldots,x_\ell\}$, where the $x_i$ are distinct. Fix a finite presentation $\langle Y\mid T\rangle$ of a group $J$ whose presentation complex has contractible universal cover. The presentation complex has one vertex, one oriented loop per generator, and one disk attached along the loop spelled by each relator. Assume that every homomorphism from $J$ to a finite group has trivial image and that a generator $y\in Y$ has image not contained in any proper normal subgroup of $J$. For $1\le i\le\ell$, take a renamed copy $\langle Y_i\mid T_i\rangle$ of $\langle Y\mid T\rangle$, with $y_i\in Y_i$ corresponding to $y$. Take the $Y_i$ pairwise disjoint and disjoint from $X$. The attachment presentation is

$$\left\langle X\sqcup\bigsqcup_{i=1}^{\ell}Y_i\ \middle|\ R\cup\bigcup_{i=1}^{\ell}T_i\cup\{x_i^{-1}y_i:1\le i\le\ell\}\right\rangle.$$

The group obtained by attachment is the group presented by this presentation.

## Depends on

- [Group](../../group-basics/group.md)
- [Eilenberg–MacLane space](../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md)

## Proof depends on

None.

## Sources

- M. R. Bridson, "Decision problems and profinite completions of groups", Journal of Algebra 326 (2011), 59–73, doi:10.1016/j.jalgebra.2010.06.019; arXiv:0810.0390v1, Section 3.2, Definition 3.3, pp. 11–12.
