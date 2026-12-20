# The two-variable language with one monadic and one proposition letter

Fix two distinct individual variables $x$ and $y$, a monadic predicate letter $P$ and a proposition letter $q$ of the [first-order modal language](../first-order-modal-logics-of-linear-frames.md). The *two-variable language with one monadic and one proposition letter* is the set of formulas built from the atomic formulas $P(x)$, $P(y)$ and $q$ and the constant $\bot$ with $\to$, $\Box$, $\forall x$ and $\forall y$; the symbols $\top$, $\neg$, $\vee$, $\wedge$, $\leftrightarrow$, $\exists$ and $\Diamond$ are defined as usual. It has no other predicate letter, and no constants, function symbols or equality. The page assumes that the formulas of the language are identified with the natural numbers by a bijection computable in both directions, so that a set of formulas of the language is a set of natural numbers.

## Remarks

The source's claims beyond the statement above. The source's unrestricted first-order modal language has countably many individual variables and countably many predicate letters of each arity, the nullary ones being the proposition letters; its primitives are $\bot$, $\to$, $\Box$ and $\forall$, and it defines the other connectives, $\exists$ and $\Diamond$, in the standard way (Section 2, p. 4). It states its results for languages with only two individual variables whose only predicate letters are one monadic letter and one proposition letter (abstract, p. 1; Theorem 5.2, p. 20), and it notes that the formula $A^\ast$ of its final reduction is written with two individual variables, the monadic letter $P$ and the proposition letter $q$ alone (Section 3.3, p. 13). The page reads the source's restricted language as this language. The source fixes no coding of formulas by natural numbers; the page adds the assumption of a coding computable in both directions.

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: the abstract, p. 1; Section 2, p. 4 (the language); Section 3.3, p. 13 (the formula $A^\ast$); and Theorem 5.2, p. 20.
