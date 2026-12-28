# Pushforward measures

Let $f:X\to Y$ be a function between measurable spaces and $\mu$ a measure on $X$. When $f$ agrees $\mu$-almost everywhere with a measurable function $g$, its pushforward assigns a measurable set $S$ the mass $\mu(g^{-1}(S))$. Mathlib defines the construction for every $f$: in the branch where no such representative exists it uses zero if $\mu=0$, and otherwise a Dirac mass at a chosen point of $Y$.

## Idea

To find the output mass of an event, ask which inputs reach it. Using a representative makes changing the function on a null set harmless; the fallback for a non-almost-everywhere-measurable function is not a preimage formula.

## Statements

- [Transporting a measure along a function](transporting-a-measure-along-a-function.md)
