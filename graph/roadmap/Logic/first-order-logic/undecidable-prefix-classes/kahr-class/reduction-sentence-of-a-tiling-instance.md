# The ∀∃∀ reduction sentence of a quadrant tiling instance

The reduction sentence of a tiling instance is a $\forall\exists\forall$ sentence with one binary relation symbol for each tile type, whose intended models over the natural numbers describe the tilings of $\mathbb N \times \mathbb N$.

Let $P = (T, H, V)$ be a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a finite set $T$ of tile types with relations $H, V \subseteq T \times T$ of allowed horizontal and vertical pairs. Its *reduction sentence* has one binary relation symbol $R_d$ for each $d \in T$ and no other relation, function or constant symbols, and no equality. It is

$$
\psi_P = \forall x\, \exists u\, \forall y\; \varphi_P(x, u, y),
$$

where the [quantifier-free](../../automated-deduction/is-quantifier-free.md) formula $\varphi_P(x, u, y)$ is the conjunction of the three formulas

$$
\bigwedge_{\substack{d, d' \in T \\ d \neq d'}} \neg\bigl(R_d(x, y) \wedge R_{d'}(x, y)\bigr), \qquad
\bigvee_{(d, d') \in H} \bigl(R_d(x, y) \wedge R_{d'}(u, y)\bigr), \qquad
\bigvee_{(d, d') \in V} \bigl(R_d(y, x) \wedge R_{d'}(y, u)\bigr).
$$

An empty conjunction is true and an empty disjunction is false. The sentence $\psi_P$ belongs to the [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (0, \omega), (0)]$.

The page assumes that tile types are natural numbers, that $R_d$ is the binary relation symbol with index $d$, and that the conjunction and the two disjunctions run over their pairs in lexicographic order, bracketed to the left.

## Remarks

Börger, Grädel and Gurevich give, for a domino system $\mathcal D = (D, H, V)$, with $D$ the finite set of dominoes, a reduction formula $\psi_{\mathcal D}$ in $[\forall\exists\forall, (0, \omega)]$ by its Skolem normal form $\forall x\, \forall y\, \varphi(x, x', y)$, with one binary predicate symbol $P_d$ for each domino $d$; its quantifier-free part conjoins a formula forbidding two dominoes at the same point $(x, y)$ with the two disjunctions for the horizontal and the vertical adjacency conditions, displayed as above with $x'$ in place of $u$ (proof of Theorem 3.1.9, pp. 91–92). Their domino systems are the quadrant tiling instances, with $H$ constraining horizontal and $V$ vertical neighbours (Definition 3.1.2, p. 89). The page writes $R_d$ for $P_d$ and $u$ for the existentially quantified variable whose Skolem term is $x'$, and adds the order of the conjunction and the disjunctions and the indexing of the symbols.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1.1, Definition 3.1.2 (p. 89), and Section 3.1.2, the proof of Theorem 3.1.9 (pp. 91–92).
