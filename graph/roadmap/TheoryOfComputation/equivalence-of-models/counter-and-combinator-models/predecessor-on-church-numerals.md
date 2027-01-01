# Predecessor on Church numerals

Write $\underline{n} = \lambda f\, x.\, f^n\, x$ for the [Church numeral](../untyped-lambda-calculus/church.md) of $n \in \mathbb{N}$, and $=_\beta$ for the β-conversion of [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md). With $\mathrm{Pair}$, $\mathrm{Fst}$ and $\mathrm{Snd}$ the terms of [ordered pairs of λ-terms](ordered-pairs-of-lambda-terms.md), let

$$G = \lambda f\, p.\, \mathrm{Pair}\, (f\, (\mathrm{Fst}\, p))\, (\mathrm{Fst}\, p), \qquad \mathrm{Pred} = \lambda y\, f\, x.\, \mathrm{Snd}\, (y\, (G\, f)\, (\mathrm{Pair}\, x\, x)).$$

Then $\mathrm{Pred}\, \underline{n + 1} =_\beta \underline{n}$ for every $n \in \mathbb{N}$, and $\mathrm{Pred}\, \underline{0} =_\beta \underline{0}$.

## Depends on

- [Church numerals](../untyped-lambda-calculus/church.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)
- [Ordered pairs of λ-terms](ordered-pairs-of-lambda-terms.md)

## Proof depends on

- [Ordered pairs of λ-terms](ordered-pairs-of-lambda-terms.md)

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slides 133–134.
