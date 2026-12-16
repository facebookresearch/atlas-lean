# The class ∃*∀²∃ with equality and one binary relation is a conservative reduction class

The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\exists^*\forall^2\exists, (0, 1), (0)]_=$ is a [conservative reduction class](../kahr-class/conservative-reduction-classes.md): its members are the prenex sentences $\exists w_1 \cdots \exists w_m\, \forall x\, \forall y\, \exists z\, \varphi$, with $m \geq 0$ and $\varphi$ [quantifier-free](../../automated-deduction/is-quantifier-free.md), built with equality from at most one binary relation symbol, without other relation symbols and without constant and function symbols.

## Remarks

Goldfarb proves the result as Theorem 5 (§6, p. 1250), in his notation $\exists \cdots \exists\forall\forall\exists(0, 1)$: for a prefix form $\Pi$, $\Pi(p, q)$ stands for the formulas with identity of prefix form $\Pi$ that use at most $p$ monadic and at most $q$ dyadic predicate letters and no letter of arity three or more, and $\Pi(\infty, q)$ for the union of the classes $\Pi(p, q)$ over all $p$ (p. 1249). His proof takes a formula $F = \forall x\, \forall y\, \exists z\, H$ of $\forall\forall\exists(\infty, 1)$ with dyadic letter $R$ and monadic letters $P_1, \ldots, P_m$, writes $D(v)$ for $\bigwedge_{1 \leq i \leq m} v \neq w_i$ and $H'$ for the result of putting $Rvw_i$ in place of each atom $P_iv$ of $H$, and sets $K = [D(z) \wedge (D(x) \wedge D(y) \to H')]$ and $G = \exists w_1 \cdots \exists w_m\, \forall x\, \forall y\, \exists z\, K$; it then shows that $F$ and $G$ either both have models or both have none, and likewise for finite models (p. 1250). Börger, Grädel and Gurevich include this class among the conservative reduction classes of their Theorem 4.0.1 (p. 150) and set its proof as Exercise 4.3.3 (p. 162). The page reads $\exists \cdots \exists$ as the prefix $\exists^*$, and Goldfarb's *conservative* (p. 1237) as a conservative reduction class in the linked sense, which, unlike Goldfarb's definition, also requires membership in the class to be decidable.

## Depends on

- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Conservative reduction classes](../kahr-class/conservative-reduction-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

- [The class ∀²∃ with equality, unary relations and one binary relation is a conservative reduction class](minimal-goedel-class-with-one-binary-relation.md)

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): §6, the definition of prefix-similarity classes, p. 1249, and Theorem 5 and its proof, p. 1250.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: Table 1.1, class (15), p. 10; Theorem 4.0.1, p. 150; and Exercise 4.3.3, p. 162.
