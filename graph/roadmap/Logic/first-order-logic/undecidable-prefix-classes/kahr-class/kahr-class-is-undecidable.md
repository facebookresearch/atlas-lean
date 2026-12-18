# The class of ∀∃∀ sentences over monadic relations and one binary relation is undecidable

Satisfiability is undecidable for prenex sentences with prefix ∀∃∀, without equality and function symbols, using any number of monadic relation symbols and a single binary relation symbol.

**Theorem (Kahr).** The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (\omega, 1), (0)]$ is undecidable: no multi-stack machine [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which sentences $\forall x\, \exists y\, \forall z\, \varphi$ are satisfiable, where $\varphi$ is [quantifier-free](../../automated-deduction/is-quantifier-free.md) and built from any number of monadic relation symbols and at most one binary relation symbol, with no relation symbols of other arities, no equality, and no constants or other function symbols.

The page assumes that the variables are $v_0, v_1, v_2, \dots$, that the relation symbols of each arity are indexed by natural numbers, and that sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, which.

## Remarks

The source's claims beyond the statement above. Börger, Grädel and Gurevich list the class, credited to Kahr (1962), first among the minimal undecidable standard prefix-vocabulary classes of pure predicate logic (Table 1.1, p. 10), and state that every prefix-vocabulary class without function symbols or equality that contains it is undecidable and indeed a conservative reduction class (Theorem 3.0.1, p. 85); [The Kahr class is a conservative reduction class](kahr-class-is-a-conservative-reduction-class.md) states the stronger property. Their proof reduces the domino problem to the Kahr–Moore–Wang class $[\forall\exists\forall, (0, \omega)]$ and that class to Kahr's class (Section 3.1, p. 87, and Figure 3.1, p. 86). The page adds the coding of sentences.

## Depends on

- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Kahr–Moore–Wang class is undecidable](kahr-moore-wang-class-is-undecidable.md)
- [A conservative reduction from the Kahr–Moore–Wang class to the Kahr class](conservative-reduction-to-the-kahr-class.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), the standard reference for the classification; read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Definition 1.3.1 (p. 8), Table 1.1 (p. 10), Theorem 3.0.1 and Figure 3.1 (pp. 85–86), and Section 3.1 (pp. 87 and 98).
- Yu. Sh. Gurevich, "The decision problem for the logic of predicates and of operations", *Algebra and Logic* 8(3):160–174, 1969, doi:[10.1007/BF02306690](https://doi.org/10.1007/BF02306690); read in the [author's copy of the English translation](https://web.eecs.umich.edu/~gurevich/Opera/13en.pdf), whose page numbers are used: Theorem 6 (p. 170), whose list of nine classes begins with $\Phi_1 = \Phi(\forall\exists\forall, (\infty, 1), \emptyset)$.
- A. S. Kahr, "Improved reductions of the Entscheidungsproblem to subclasses of ∀∃∀ formulas", in *Proceedings of the Symposium on Mathematical Theory of Automata*, Polytechnic Institute of Brooklyn, 1962, pp. 57–70 (not read; unverified) (original source, cited from Börger, Grädel and Gurevich, annotated bibliography, entry 287, p. 450).
