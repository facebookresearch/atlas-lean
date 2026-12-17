# Test for zero on Church numerals

Write $\underline{n} = \lambda f\, x.\, f^n\, x$ for the [Church numeral](../untyped-lambda-calculus/church.md) of $n \in \mathbb{N}$, $\mathrm{True} = \lambda x\, y.\, x$ and $\mathrm{False} = \lambda x\, y.\, y$ for the [Church booleans](../untyped-lambda-calculus/church-bool.md), and $=_\beta$ for the β-conversion of [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md). Let

$$\mathrm{Eq}_0 = \lambda x.\, x\, (\lambda y.\, \mathrm{False})\, \mathrm{True}.$$

Then $\mathrm{Eq}_0\, \underline{0} =_\beta \mathrm{True}$, and $\mathrm{Eq}_0\, \underline{n + 1} =_\beta \mathrm{False}$ for every $n \in \mathbb{N}$.

## Depends on

- [Church numerals](../untyped-lambda-calculus/church.md)
- [Church booleans](../untyped-lambda-calculus/church-bool.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 131.
