# The two-variable language with one monadic and one proposition letter

Fix two distinct individual variables $x$ and $y$, a monadic predicate letter $P$ and a proposition letter $q$ of the [first-order modal language](../first-order-modal-logics-of-linear-frames.md). The *two-variable language with one monadic and one proposition letter* is the set of formulas built from the atomic formulas $P(x)$, $P(y)$ and $q$ and the constant $\bot$ with $\to$, $\Box$, $\forall x$ and $\forall y$; the symbols $\top$, $\neg$, $\vee$, $\wedge$, $\leftrightarrow$, $\exists$ and $\Diamond$ are defined as usual. It has no other predicate letter, and no constants, function symbols or equality. The page assumes that the formulas of the language are identified with the natural numbers by a bijection computable in both directions, so that a set of formulas of the language is a set of natural numbers.

## Remarks

The source's unrestricted language "contains countably many individual variables; countably many predicate letters of every arity, including 0 (nullary predicate letters are also called proposition letters); the propositional constant $\bot$ (falsity), the binary propositional connective $\to$, the unary modal connective $\Box$ and the quantifier $\forall$. Formulas as well as the symbols $\top$, $\neg$, $\vee$, $\wedge$, $\leftrightarrow$, $\exists$ and $\Diamond$ are defined in the usual way." (p. 4). Its results are stated "in languages with two individual variables, one monadic predicate letter and one proposition letter" (abstract, p. 1; Theorem 5.2, p. 20), and of the formula of its final reduction it notes: "Observe that $A^\ast$ contains only two individual variables, a monadic letter $P$ and a proposition letter $q$." (p. 13). The page reads the phrase as this language. The source fixes no coding of formulas by natural numbers; the page adds the assumption of a coding computable in both directions.

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: the abstract, p. 1; Section 2, p. 4 (the language); Section 3.3, p. 13 (the formula $A^\ast$); and Theorem 5.2, p. 20.
