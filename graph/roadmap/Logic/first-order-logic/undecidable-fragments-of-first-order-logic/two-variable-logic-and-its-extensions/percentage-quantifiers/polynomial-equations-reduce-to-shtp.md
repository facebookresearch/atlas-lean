# Every polynomial equation reduces to an input of SHTP with the same solvability over ℕ

There is a computable map that sends each polynomial $f$ with integer coefficients to an input $\varepsilon_f$ of [SHTP](simpler-hilbert-s-tenth-problem.md) such that $f$ has a zero in the natural numbers if and only if $\varepsilon_f$ has a solution over $\mathbb N$.

Let $\mathbb N = \{0, 1, 2, \dots\}$. There is a map $f \mapsto \varepsilon_f$ from the polynomials $f \in \mathbb{Z}[x_1, \dots, x_n]$, for all $n \ge 1$, to the inputs of SHTP such that, for every such $f$,

$$
\exists\, (a_1, \dots, a_n) \in \mathbb{N}^n \;\; f(a_1, \dots, a_n) = 0 \quad\text{if and only if}\quad \varepsilon_f \text{ has a solution over } \mathbb N,
$$

and some [multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md) computes the code of $\varepsilon_f$ from the code of $f$.

The page assumes that a polynomial is given by an [input of Hilbert's tenth problem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md), its number $n$ of unknowns and its list of terms, each a list of exponents with the code of an integer coefficient, under a fixed bijection between $\mathbb Z$ and $\mathbb N$ computable in both directions, and that such inputs and the inputs of SHTP are coded by natural numbers through codings computable in both directions, as on the SHTP page.

## Remarks

The statement is the reduction sketched in Section 3.1 of the source, just before Definition 2 (p. 36:6). After recalling that solvability over $\mathbb N$ of diophantine equations, that is, of polynomial equations with integer coefficients, is undecidable, the source says that routine transformations turn any diophantine equation into a system of equations with the same solvability in which each equation adds or multiplies two variables or sets a variable to one, for example by rearranging the terms with negative coefficients, by writing powers as products and by giving partial sums and products fresh variables. The page reads a diophantine equation as an equation $f = 0$ with $f \in \mathbb{Z}[x_1, \dots, x_n]$, and the reduction as a map computable on codes; the source fixes no coding, and the page adds it.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](simpler-hilbert-s-tenth-problem.md)
- [Inputs of Hilbert's tenth problem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1, the paragraph before Definition 2, p. 36:6.
