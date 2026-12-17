# λ-definable partial functions

Write $\underline{n} = \lambda f\, x.\, f^n\, x$ for the [Church numeral](../untyped-lambda-calculus/church.md) of $n \in \mathbb{N}$, where $M^0\, N = N$ and $M^{k+1}\, N = M\, (M^k\, N)$, and $=_\beta$ for β-conversion of untyped λ-terms, with β-normal forms, as in [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md).

Let $n \in \mathbb{N}$ and let $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ be a partial function. A closed λ-term $F$ *represents* $f$ if for all $(x_1, \dots, x_n) \in \mathbb{N}^n$ and $y \in \mathbb{N}$:

- if $f(x_1, \dots, x_n) = y$, then $F\, \underline{x_1} \cdots \underline{x_n} =_\beta \underline{y}$;
- if $f(x_1, \dots, x_n)$ is undefined, then $F\, \underline{x_1} \cdots \underline{x_n}$ has no β-normal form.

The partial function $f$ is *λ-definable* if some closed λ-term represents it.

## Depends on

- [Church numerals](../untyped-lambda-calculus/church.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 118 (Church numerals and the notation $M^n\, N$) and slide 119 (the definition).
- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 2, Section 2, p. 32: the same notion, called representation, for a term that need not be closed.
