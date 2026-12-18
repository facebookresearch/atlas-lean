# The Kahr–Moore–Wang class is undecidable

Satisfiability is undecidable for prenex sentences with prefix ∀∃∀ whose only symbols are binary relation symbols, without equality.

**Theorem (Kahr, Moore and Wang).** The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (0, \omega), (0)]$ is undecidable: no multi-stack machine [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which sentences $\forall x\, \exists u\, \forall y\, \varphi$ are satisfiable, where $\varphi$ is [quantifier-free](../../automated-deduction/is-quantifier-free.md) and built from any number of binary relation symbols, with no relation symbols of other arities, no equality, and no constants or other function symbols.

The page assumes that the variables are $v_0, v_1, v_2, \dots$, that the relation symbols of each arity are indexed by natural numbers, and that sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, which.

## Remarks

The source's claims beyond the statement above. Kahr, Moore and Wang call a $\forall\exists\forall$ formula $\forall x\, \exists u\, \forall y\, Mxuy$ (quantifier-free $M$, no equality, no function symbols) *restricted* when it has only dyadic predicate letters $G_i$ and only the atoms $G_ixy$, $G_iyx$, $G_iuy$, $G_iyu$. Their Main Theorem (p. 365) has two parts: no algorithm decides which restricted formulas are satisfiable (MTa), and the restricted formulas form a reduction type, so that every formula of the predicate calculus with equality and function symbols is effectively transformed into a restricted one that is satisfiable exactly when it is (MTb). Their Extended Main Theorem keeps both parts for each of the four distinguished subcases (p. 366), obtained by dropping exactly one of the four atom forms (pp. 365–366). Börger, Grädel and Gurevich prove that the class is a conservative reduction class (Theorem 3.1.9, p. 91), which [The Kahr–Moore–Wang class is a conservative reduction class](kahr-moore-wang-class-is-a-conservative-reduction-class.md) states. The page adds the coding of sentences.

## Depends on

- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling reduces to satisfiability in the Kahr–Moore–Wang class](quadrant-tiling-reduces-to-the-kahr-moore-wang-class.md)
- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. S. Kahr, E. F. Moore and H. Wang, "Entscheidungsproblem reduced to the ∀∃∀ case", *Proceedings of the National Academy of Sciences of the USA* 48(3):365–377, 1962, doi:[10.1073/pnas.48.3.365](https://doi.org/10.1073/pnas.48.3.365); read in the scan of the printed article at [Europe PMC (PMC220786)](https://europepmc.org/articles/PMC220786), whose page numbers are used: Section 1, the definitions, the Main Theorem and the Extended Main Theorem (pp. 365–366).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1.1 (pp. 89–90, Berger's undecidability of the domino problem for $\mathbb N \times \mathbb N$) and Section 3.1.2, Theorem 3.1.9 and its proof (pp. 91–92).
