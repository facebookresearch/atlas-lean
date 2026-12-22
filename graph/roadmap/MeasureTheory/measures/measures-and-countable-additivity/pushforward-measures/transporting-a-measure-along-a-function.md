# Transporting a measure along a function

Let $f:X\to Y$ be a function between measurable spaces and $\mu$ a measure on $X$. When $f$ agrees $\mu$-almost everywhere with a measurable function $g$, its pushforward assigns a measurable set $S$ the mass $\mu(g^{-1}(S))$. Mathlib defines the construction for every $f$: in the branch where no such representative exists it uses zero if $\mu=0$, and otherwise a Dirac mass at a chosen point of $Y$.

Source: Mathlib, [`MeasureTheory.Measure.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L95 "MeasureTheory.Measure.map").
