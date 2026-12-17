# Ordered pairs of λ-terms

Let $\mathrm{True} = \lambda x\, y.\, x$ and $\mathrm{False} = \lambda x\, y.\, y$ be the [Church booleans](../untyped-lambda-calculus/church-bool.md), and let

$$\mathrm{Pair} = \lambda x\, y\, f.\, f\, x\, y, \qquad \mathrm{Fst} = \lambda f.\, f\, \mathrm{True}, \qquad \mathrm{Snd} = \lambda f.\, f\, \mathrm{False}.$$

For all untyped λ-terms $M$ and $N$, with $=_\beta$ the β-conversion of [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md), $\mathrm{Fst}\, (\mathrm{Pair}\, M\, N) =_\beta M$ and $\mathrm{Snd}\, (\mathrm{Pair}\, M\, N) =_\beta N$.

## Depends on

- [Church booleans](../untyped-lambda-calculus/church-bool.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [Conditional on Church booleans](conditional-on-church-booleans.md)

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 132.
