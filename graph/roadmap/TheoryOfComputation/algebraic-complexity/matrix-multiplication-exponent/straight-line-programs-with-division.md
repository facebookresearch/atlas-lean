# Straight-line programs with division and their product-and-quotient count

Fix a field $F$ and a finite set $X$ of indeterminates. A *straight-line program with division* over $F$ on $X$ is a finite sequence of registers, each of which is a constant of $F$, an indeterminate in $X$, or the sum, difference, product or quotient of two earlier registers. Registers take values in the field $F(X)$ of rational functions, and the program is *valid* if the value of the denominator of every quotient register is a nonzero rational function. A valid program *computes* a family of elements of $F(X)$ if each of them equals the value of a specified register, as an identity in $F(X)$ and not as functions on $F$. Its *product-and-quotient count* is the number of its product and quotient registers.

## Depends on

None.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Section 2, Definitions 2.2 and 2.4 (computations in a structure with operations and their costs), here for the structure $F(X)$ with the operations $+$, $-$, $\cdot$ and $/$, division only by nonzero elements, the constants of $F$ and the indeterminates as inputs (footnote 2), and cost $1$ for each product and quotient and $0$ for each sum and difference.
- OpenAI, [Rational program cost and nonlinear gate count](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L20-L45) and [Values, validity and correctness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L63-L119) (a Lean development outside this repository's checks; not a settling source).
