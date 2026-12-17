# The Gödel class with equality is undecidable

The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall^2\exists^*, \mathrm{all}, (0)]_=$, Goldfarb's Gödel class with identity, is undecidable: no multi-stack machine [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which prenex sentences $\forall x\, \forall y\, \exists z_1 \cdots \exists z_n\, \varphi$, with $n \geq 0$ and $\varphi$ [quantifier-free](../../automated-deduction/is-quantifier-free.md), built from relation symbols of any arities and equality, without constant and function symbols, are true in some structure. The page assumes that the variables are $v_0, v_1, v_2, \ldots$, that there are countably many relation symbols of each arity, and that the sentences are coded by natural numbers by a bijection computable in both directions.

## Remarks

Goldfarb proves the theorem as Theorem 1 (§2, p. 1241) for his Gödel class with identity, which he defines by the prefix $\forall\forall\exists \cdots \exists$, matrices with any predicate letters and the identity sign, and no function signs or individual constants; he calls a class solvable when satisfiability is decidable for its members (p. 1237). The page reads $\forall\forall\exists \cdots \exists$ as the prefix $\forall^2\exists^*$ and *unsolvable* as not decidable by a multi-stack machine, and adds the assumptions on the variables, the symbols and the coding.

The source's claims beyond the statement above. Goldfarb recalls that the $\forall\forall\exists \cdots \exists$ class without identity was proved solvable more than fifty years earlier (his references [4], [12] and [17]), and that at the end of his reference [5] Gödel asserted that the method he had used for the class without identity also shows that every satisfiable formula of the class with identity has a finite model; Theorem 1 shows that this assertion is wrong (p. 1237).

## Depends on

- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

- [Goldfarb's formula F with a zero and a successor relation](goldfarb-formula-f.md)
- [Goldfarb's formula F holds in its intended interpretation over the natural numbers](goldfarb-formula-f-holds-over-the-naturals.md)
- [Every model of Goldfarb's formula F contains a successor chain from a unique zero](models-of-goldfarb-formula-f-contain-a-successor-chain.md)
- [A ∀∃∀ sentence is satisfiable exactly when its Skolem form holds over the natural numbers](../kahr-class/skolem-form-over-the-natural-numbers.md)
- [The Kahr–Moore–Wang class is undecidable](../kahr-class/kahr-moore-wang-class-is-undecidable.md)
- [Prenex transformation preserves equivalence](../../automated-deduction/prenex-transformation-preserves-equivalence.md)
- [The pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): the introduction, p. 1237, and §2, Theorem 1 and its proof, pp. 1239–1241.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: Corollary 4.3.6 and its proof, p. 163, a reduction, by means of the formula NUM, from the Kahr–Moore–Wang class $[\forall\exists\forall, (0, \omega), (0)]$ into the subclass $[\forall^2\exists^*, (\omega, \omega), (0)]_=$ of the Gödel class with equality; and Table 1.2, class (2), p. 11, the Gödel–Kalmár–Schütte class $[\exists^*\forall^2\exists^*, \mathrm{all}, (0)]$ without equality among the decidable classes.
