# Serre's Property (FA) and algebraic characterization

A group $G$ has Serre's property (FA) (every inversion-free action of $G$ on a tree has a global fixed vertex) if and only if $G$ is not a nontrivial amalgamated free product, has no surjection onto $\mathbb{Z}$, and is not the union of a strictly ascending chain of proper subgroups.

A group $G$ has **Serre's property (FA)** if every action of $G$ without inversions on any Serre tree $T$ fixes at least one vertex of $T$.

**Theorem (Serre, Ch. I, §6.1, Theorem 15 and remark).** A group $G$ has property (FA) if and only if all three of the following conditions hold:

1. $G$ is not isomorphic to a nontrivial amalgamated free product $A *_C B$ ($A \ne C \ne B$);
2. $G$ has no quotient isomorphic to $\mathbb{Z}$ (equivalently $\operatorname{Hom}(G, \mathbb{Z}) = 0$); and
3. $G$ is not the union of a strictly ascending sequence $G_1 \subsetneq G_2 \subsetneq \cdots$ of proper subgroups (for countable $G$, this is equivalent to $G$ being finitely generated).

**Key examples.** Every finite group has property (FA); $\mathrm{SL}_3(\mathbb{Z})$ (and more generally $\mathrm{SL}_n(\mathbb{Z})$ for $n \ge 3$) has property (FA) (Serre, §6.6, Theorem 16); every discrete group with Kazhdan's property (T) has property (FA) via Delorme–Guichardet ((T) $\Rightarrow$ (FH)) and Watatani's theorem ((FH) $\Rightarrow$ (FA)). By contrast, $\mathbb{Z}$, $F_r$ ($r \ge 1$), and $\mathrm{SL}_2(\mathbb{Z})$ fail property (FA).

**Proof outline.** If $G$ violates (1), $G$ acts without inversions on its amalgam Bass–Serre tree with no fixed vertex; if $G \twoheadrightarrow \mathbb{Z}$, $G$ acts by translations on the bi-infinite line; if $G = \bigcup_{n=1}^\infty G_n$ is a strictly ascending union, $G$ acts without fixed vertices on the coset tree with vertices $\bigsqcup_n G / G_n$ and edges connecting $g G_n$ to $g G_{n+1}$. Conversely, suppose $G$ satisfies (1)–(3) and acts without inversions on a tree $T$. If $G$ had no fixed vertex, consider the quotient graph $Y = G \backslash T$: if $Y$ contained a cycle (not a tree), $G$ would surject onto $\pi_1(Y) \twoheadrightarrow \mathbb{Z}$, violating (2); thus $Y$ is a tree. If $Y$ contained an edge whose removal separates $Y$ into two subtrees with vertex stabilizers strictly smaller than $G$, collapsing both subtrees gives a nontrivial amalgam decomposition of $G$, violating (1); otherwise taking a ray of strictly increasing vertex stabilizers yields a strictly ascending chain covering $G$, violating (3).

## Depends on

- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Amalgamated free product (pushout of groups)](../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)
- [Serre's fixed-point lemma for finitely generated groups acting on trees](serre-fixed-point-lemma-for-trees.md)

## Proof depends on

- [Bass–Serre tree characterization of amalgamated free products](amalgam-tree-characterization.md)
- [Fundamental theorem of Bass–Serre theory](fundamental-theorem-of-bass-serre-theory.md)
- [Delorme–Guichardet theorem: property (T) and property (FH)](../lattices-and-rigidity/kazhdan-property-t/delorme-guichardet-theorem-property-fh.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 6.1 (Theorem 15 and remark) and Section 6.6 (Theorem 16).
- Yasuo Watatani, *Property T of Kazhdan implies property FA of Serre*, Mathematica Japonica 27 (1982), 97–103.
