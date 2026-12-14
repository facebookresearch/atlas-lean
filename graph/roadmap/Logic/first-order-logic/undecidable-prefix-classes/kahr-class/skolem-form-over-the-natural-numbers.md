# A ∀∃∀ sentence is satisfiable exactly when its Skolem form holds over the natural numbers

For a $\forall\exists\forall$ sentence without equality and function symbols, satisfiability is equivalent to satisfiability over the natural numbers with the existential witness fixed as the successor.

Let $M(x, u, y)$ be a quantifier-free first-order formula without equality, constants and other function symbols, in which no variable other than $x$, $u$ and $y$ occurs. Then the sentence

$$
\forall x\, \exists u\, \forall y\; M(x, u, y)
$$

is satisfiable if and only if there is a structure with universe $\mathbb N$, interpreting the relation symbols of $M$, in which $M(m, m + 1, n)$ holds for all $m, n \in \mathbb N$.

## Remarks

Kahr, Moore and Wang state: "LEMMA 1. A formula $\forall x \exists u \forall y Mxuy$, in which $M$ is quantifier-free and contains neither the equality sign nor function symbols, is satisfiable if and only if $\forall x \forall y Mxx'y$, $x'$ being short for $x + 1$, is satisfiable in the domain of natural numbers." (p. 368), and describe it as a special consequence of the fundamental theorem of logic: "For our purpose, it is sufficient to use the following special consequence of the fundamental theorem of logic" (p. 368). Börger, Grädel and Gurevich prove that every formula is satisfiable over the same domains as its Skolem normal form (Theorem 2.1.8, p. 25) and that the universal closure of a quantifier-free formula without equality is satisfiable exactly when it has a canonical model, whose universe consists of the terms built from the constants and function symbols of the formula, a new constant being added when there is none (Definition 2.1.10, p. 26, and Theorem 2.1.12, p. 27). The page reads the source's formula as having no variables other than $x$, $u$ and $y$.

## Depends on

None.

## Proof depends on

- [Skolemization preserves satisfiability](../../automated-deduction/skolemization-preserves-satisfiability.md)
- [Clausal normal form preserves satisfiability](../../automated-deduction/clausal-normal-form-preserves-satisfiability.md)
- [Herbrand models suffice for clause sets](../../automated-deduction/herbrand-models-suffice-for-clause-sets.md)

## Sources

- A. S. Kahr, E. F. Moore and H. Wang, "Entscheidungsproblem reduced to the ∀∃∀ case", *Proceedings of the National Academy of Sciences of the USA* 48(3):365–377, 1962, doi:[10.1073/pnas.48.3.365](https://doi.org/10.1073/pnas.48.3.365); read in the scan of the printed article at [Europe PMC (PMC220786)](https://europepmc.org/articles/PMC220786), whose page numbers are used: Section 2, Lemma 1 and the paragraphs around it (p. 368).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 2.1, Theorem 2.1.8 (p. 25), Definition 2.1.10 (p. 26) and Theorem 2.1.12 (p. 27).
