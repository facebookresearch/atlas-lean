# A ∀∃∀ sentence is satisfiable exactly when its Skolem form holds over the natural numbers

For a $\forall\exists\forall$ sentence without equality and function symbols, satisfiability is equivalent to satisfiability over the natural numbers with the existential witness fixed as the successor.

Let $M(x, u, y)$ be a [quantifier-free](../../automated-deduction/is-quantifier-free.md) first-order formula without equality, constants and other function symbols, in which no variable other than $x$, $u$ and $y$ occurs. Then the sentence

$$
\forall x\, \exists u\, \forall y\; M(x, u, y)
$$

is satisfiable if and only if there is a structure with universe $\mathbb N$, interpreting the relation symbols of $M$, in which $M(m, m + 1, n)$ holds for all $m, n \in \mathbb N$.

## Remarks

The source's claims beyond the statement above. Kahr, Moore and Wang state the result as Lemma 1 (p. 368): a formula $\forall x\, \exists u\, \forall y\, Mxuy$, with $M$ quantifier-free and without equality and function symbols, is satisfiable exactly when $\forall x\, \forall y\, Mxx'y$, with $x'$ read as $x + 1$, is satisfiable over the natural numbers. They introduce it as a corollary of the fundamental theorem of logic that suffices for their aims (p. 368). Börger, Grädel and Gurevich prove that a formula and its Skolem normal form have models over exactly the same domains (Theorem 2.1.8, p. 25), and that, for a quantifier-free formula without equality, its universal closure has a model exactly when it has a canonical model, whose universe consists of the terms built from the constants and function symbols of the formula, a new constant being added when there is none (Definition 2.1.10, p. 26, and Theorem 2.1.12, p. 27). The page adds that no variable other than $x$, $u$ and $y$ occurs in $M$.

## Depends on

- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

- [Skolemization preserves satisfiability](../../automated-deduction/skolemization-preserves-satisfiability.md)
- [Clausal normal form preserves satisfiability](../../automated-deduction/clausal-normal-form-preserves-satisfiability.md)
- [Herbrand models suffice for clause sets](../../automated-deduction/herbrand-models-suffice-for-clause-sets.md)

## Sources

- A. S. Kahr, E. F. Moore and H. Wang, "Entscheidungsproblem reduced to the ∀∃∀ case", *Proceedings of the National Academy of Sciences of the USA* 48(3):365–377, 1962, doi:[10.1073/pnas.48.3.365](https://doi.org/10.1073/pnas.48.3.365); read in the scan of the printed article at [Europe PMC (PMC220786)](https://europepmc.org/articles/PMC220786), whose page numbers are used: Section 2, Lemma 1 and the paragraphs around it (p. 368).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 2.1, Theorem 2.1.8 (p. 25), Definition 2.1.10 (p. 26) and Theorem 2.1.12 (p. 27).
