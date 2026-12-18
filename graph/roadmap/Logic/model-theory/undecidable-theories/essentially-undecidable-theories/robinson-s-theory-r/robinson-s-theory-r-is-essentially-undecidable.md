# Robinson's theory R is essentially undecidable

[Robinson's theory R](robinson-s-theory-r.md) is [essentially undecidable](../essentially-undecidable-theory.md): every consistent extension of $\mathsf R$ in the [language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md) is undecidable, that is, the set of codes of its theorems is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the terms and formulas of the language of arithmetic are coded by natural numbers through a coding computable in both directions: the code of a term or formula is computable from it, and from a number one can compute whether it codes a term or a formula and, if it does, which one; and that the code of the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) $\underline n$ is a computable function of $n$.

## Remarks

The source's claims beyond the statement above. Kurahashi and Visser credit Tarski, Mostowski and Robinson, *Undecidable Theories*, with proving the essential undecidability of the original R, that is, the undecidability of all its consistent extensions (p. 290), and Murwanashyaka, Pakhomov and Visser cite R and Q, with a reference to the same book, as prime instances of essential undecidability (p. 1161). Jeřábek notes that the book discusses representability of recursive functions chiefly because it implies essential undecidability (p. 7). The sources fix no coding; the page adds it.

## Depends on

- [Robinson's theory R](robinson-s-theory-r.md)
- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Consistent set of formulas](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Every total recursive function is represented in Robinson's theory R](recursive-functions-are-represented-in-r.md)
- [A decidable predicate is represented when its characteristic function is](predicate-represented-through-its-characteristic-function.md)
- [A theory that represents every recursive set of naturals is essentially undecidable](representing-every-recursive-set-gives-essential-undecidability.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [A set is decidable iff its characteristic function is partial recursive](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-reducibility/computable-pred-iff-partrec-char-fun.md)

## Sources

- T. Kurahashi and A. Visser, "Certified $\Sigma_1$-sentences", *The Journal of Symbolic Logic* 91(1):288–316, 2026, doi:10.1017/jsl.2024.84; read in the publisher's open-access PDF, with its page numbers: Section 2, p. 290.
- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read in the publisher's version, with its page numbers: Section 2, p. 1161.
- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, p. 7.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter II, pp. 37–73: the original theorem, cited through the papers above; not read.
