# The Kahr class is a conservative reduction class

Every first-order formula can be translated, computably, into a ∀∃∀ sentence over monadic relation symbols and a single binary relation symbol, preserving satisfiability and finite satisfiability.

**Theorem (Kahr).** The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (\omega, 1), (0)]$ is a [conservative reduction class](conservative-reduction-classes.md): there is a function, computed on codes by a multi-stack machine, that sends each first-order formula $\psi$, with equality and function symbols allowed, to a sentence $\forall x\, \exists y\, \forall z\, \varphi$, with $\varphi$ [quantifier-free](../../automated-deduction/is-quantifier-free.md) and built from monadic relation symbols and at most one binary relation symbol, without equality, constants and other function symbols, that is satisfiable if and only if $\psi$ is satisfiable and finitely satisfiable if and only if $\psi$ is finitely satisfiable.

The page assumes the coding of formulas of [Conservative reductions](conservative-reductions.md).

## Remarks

The source's claims beyond the statement above. Börger, Grädel and Gurevich state the theorem as Theorem 3.1.1 (p. 87), crediting it to Kahr, and obtain it from two results that together establish it (Section 3.1, pp. 87 and 98): Theorem 3.1.9 (p. 91), stated by [The Kahr–Moore–Wang class is a conservative reduction class](kahr-moore-wang-class-is-a-conservative-reduction-class.md), and Theorem 3.1.14 (p. 98), stated by [A conservative reduction from the Kahr–Moore–Wang class to the Kahr class](conservative-reduction-to-the-kahr-class.md). Gurevich's Theorem 6 (p. 170) concerns the classes of his Definition 9 (p. 166) that contain no operation symbols, in a language without the equality sign (Chapter 2, Section 1, p. 169): for a closed set $\Pi$ of prefixes and a sequence $S$ as in Definition 9, the class of prenex sentences without free variables or operation symbols whose prefix lies in $\Pi$ and which have, for each positive integer $i$, at most $S_i$ distinct predicate symbols with at least $i$ places. Such a class, he states, is strongly reducing exactly when it contains at least one of nine listed classes in the notation of his Definition 8 (p. 165), which bounds instead the number of predicate symbols with exactly $i$ places; the first of the nine is $\Phi_1 = \Phi(\forall\exists\forall, (\infty, 1), \emptyset)$. He refers to his earlier paper [2] for the result. The page adds the coding of formulas.

## Depends on

- [Conservative reduction classes](conservative-reduction-classes.md)
- [Conservative reductions](conservative-reductions.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

- [The Kahr–Moore–Wang class is a conservative reduction class](kahr-moore-wang-class-is-a-conservative-reduction-class.md)
- [A conservative reduction from the Kahr–Moore–Wang class to the Kahr class](conservative-reduction-to-the-kahr-class.md)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1, Theorem 3.1.1 and the plan of its proof (p. 87), Theorem 3.1.9 (p. 91) and Theorem 3.1.14 with the paragraph before it (p. 98).
- Yu. Sh. Gurevich, "The decision problem for the logic of predicates and of operations", *Algebra and Logic* 8(3):160–174, 1969, doi:[10.1007/BF02306690](https://doi.org/10.1007/BF02306690); read in the [author's copy of the English translation](https://web.eecs.umich.edu/~gurevich/Opera/13en.pdf), whose page numbers are used: Definitions 8 and 9 (pp. 165–166), Chapter 2, Section 1 (p. 169), and Definition 13, Lemma 17 and Theorem 6 (p. 170).
- A. S. Kahr, "Improved reductions of the Entscheidungsproblem to subclasses of ∀∃∀ formulas", in *Proceedings of the Symposium on Mathematical Theory of Automata*, Polytechnic Institute of Brooklyn, 1962, pp. 57–70 (not read; unverified) (original source, cited from Börger, Grädel and Gurevich, annotated bibliography, entry 287, p. 450).
