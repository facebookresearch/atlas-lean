# The Kahr class is a conservative reduction class

Every first-order formula can be translated, computably, into a ∀∃∀ sentence over monadic relation symbols and a single binary relation symbol, preserving satisfiability and finite satisfiability.

**Theorem (Kahr).** The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (\omega, 1), (0)]$ is a [conservative reduction class](conservative-reduction-classes.md): there is a function, computed on codes by a multi-stack machine, that sends each first-order formula $\psi$, with equality and function symbols allowed, to a sentence $\forall x\, \exists y\, \forall z\, \varphi$, with $\varphi$ quantifier-free and built from monadic relation symbols and at most one binary relation symbol, without equality, constants and other function symbols, that is satisfiable if and only if $\psi$ is satisfiable and finitely satisfiable if and only if $\psi$ is finitely satisfiable.

The page assumes the coding of formulas of [Conservative reductions](conservative-reductions.md).

## Remarks

Börger, Grädel and Gurevich state the theorem as Theorem 3.1.1 (p. 87), crediting it to Kahr, and prove it from the conservative reduction class property of the Kahr–Moore–Wang class $[\forall\exists\forall, (0, \omega)]$ (Theorem 3.1.9, p. 91) and a conservative reduction of that class to Kahr's class (Theorem 3.1.14, p. 98), which together establish it (Section 3.1, pp. 87 and 98). Gurevich states: "$\psi$ is a strongly reducing class if and only if it contains at least one of the following nine classes:", the first being "$\Phi_1 = \Phi(\forall\exists\forall, (\infty, 1), \emptyset)$" (Theorem 6, p. 170), introduced by "There holds (see [2])" (p. 170). The page adds the coding of formulas.

## Depends on

- [Conservative reduction classes](conservative-reduction-classes.md)
- [Conservative reductions](conservative-reductions.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)

## Proof depends on

- [The Kahr–Moore–Wang class is a conservative reduction class](kahr-moore-wang-class-is-a-conservative-reduction-class.md)
- [A conservative reduction from the Kahr–Moore–Wang class to the Kahr class](conservative-reduction-to-the-kahr-class.md)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1, Theorem 3.1.1 and the plan of its proof (p. 87), Theorem 3.1.9 (p. 91) and Theorem 3.1.14 with the paragraph before it (p. 98).
- Yu. Sh. Gurevich, "The decision problem for the logic of predicates and of operations", *Algebra and Logic* 8(3):160–174, 1969, doi:[10.1007/BF02306690](https://doi.org/10.1007/BF02306690); read in the [author's copy of the English translation](https://web.eecs.umich.edu/~gurevich/Opera/13en.pdf), whose page numbers are used: Definition 13, Lemma 17 and Theorem 6 (p. 170).
- A. S. Kahr, "Improved reductions of the Entscheidungsproblem to subclasses of ∀∃∀ formulas", in *Proceedings of the Symposium on Mathematical Theory of Automata*, Polytechnic Institute of Brooklyn, 1962, pp. 57–70 (original source, cited from Börger, Grädel and Gurevich, entry 287, p. 450; not read).
