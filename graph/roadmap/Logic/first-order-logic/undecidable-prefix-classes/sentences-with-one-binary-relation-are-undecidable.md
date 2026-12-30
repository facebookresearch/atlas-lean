# Sentences with one binary relation symbol and no equality are undecidable

Satisfiability is undecidable for prenex first-order sentences without equality, constants and function symbols whose only relation symbol is one binary relation symbol.

**Theorem (Kalmár; Kalmár and Surányi).** The [prefix-vocabulary class](prefix-vocabulary-classes.md) $[\mathrm{all}, (0, 1), (0)]$ is undecidable: no multi-stack machine [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which prenex sentences $Q_1 x_1 \cdots Q_n x_n\, \varphi$, with each $Q_i \in \{\exists, \forall\}$ and $\varphi$ quantifier-free, built from atomic formulas $R(x, y)$ for one binary relation symbol $R$, without equality, constants and function symbols, are true in some structure. The page assumes that the variables are $v_0, v_1, v_2, \dots$ and that the sentences are coded by natural numbers by a bijection computable in both directions.

## Remarks

The source's claims beyond the statement above. Börger, Grädel and Gurevich list the subclass $[\forall^*\exists, (0, 1), (0)]$, credited to Kalmár and Surányi (1950), among the minimal undecidable standard classes of pure predicate logic (Table 1.1, p. 10), and prove that it is a conservative reduction class (Corollary 3.1.24, p. 113). They credit Kalmár (1936) with the reduction class $[\mathrm{all}, (0, 1)]$ (Section 3.4, p. 146, and the introduction, p. 6), and refer to $[\mathrm{all}, (0, 1), (0)]$, the class of sentences without function symbols or equality over one binary relation symbol, as a conservative reduction class by the results of their Chapter 3 (Exercise 5.3.6, p. 222). The book proves the theorem of Church and Turing that no algorithm decides the Entscheidungsproblem (Theorem 2.1.1, p. 19), derives from it that the validity problem of every reduction class for validity is undecidable (p. 24), and defines a reduction class for satisfiability as a class of formulas to which a recursive function maps every first-order formula, preserving satisfiability (Definition 2.1.6, p. 24). The page takes undecidability to mean that no multi-stack machine decides the class, and adds the assumption on the coding.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Kalmár–Surányi class with prefix ∀*∃ is undecidable](kalmar-suranyi-forall-star-exists.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: the introduction, p. 6; Definition 1.3.1, p. 8; Table 1.1, p. 10; Section 2.1.1, Theorem 2.1.1, p. 19, and Definition 2.1.6, p. 24; Theorem 3.1.23 and Corollary 3.1.24, pp. 112–113; the historical remarks of Section 3.4, p. 146; and Exercise 5.3.6, p. 222.
- For undecidability of classes containing the Kalmár–Surányi class: Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.0.1, p. 85 (read in the same copy on 24 December 2026).
- L. Kalmár, "Zurückführung des Entscheidungsproblems auf den Fall von Formeln mit einer einzigen, binären, Funktionsvariablen", *Compositio Mathematica* 4:137–144, 1936 (the reduction to a single binary predicate, cited from Börger, Grädel and Gurevich, not read).
- L. Kalmár and J. Surányi, "On the reduction of the decision problem, third paper: Pepis prefix, a single binary predicate", *The Journal of Symbolic Logic* 15:161–173, 1950 (the class $[\forall^*\exists, (0, 1)]$, cited from Börger, Grädel and Gurevich, not read).
