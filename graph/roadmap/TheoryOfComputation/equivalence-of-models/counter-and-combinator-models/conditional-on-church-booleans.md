# Conditional on Church booleans

Let $\mathrm{True} = \lambda x\, y.\, x$ and $\mathrm{False} = \lambda x\, y.\, y$ be the [Church booleans](../untyped-lambda-calculus/church-bool.md), and let $\mathrm{If} = \lambda f\, x\, y.\, f\, x\, y$. For all untyped λ-terms $M$ and $N$, with $=_\beta$ the β-conversion of [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md),

$$\mathrm{If}\ \mathrm{True}\ M\ N =_\beta \mathrm{True}\ M\ N =_\beta M, \qquad \mathrm{If}\ \mathrm{False}\ M\ N =_\beta \mathrm{False}\ M\ N =_\beta N.$$

## Depends on

- [Church booleans](../untyped-lambda-calculus/church-bool.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 130.
