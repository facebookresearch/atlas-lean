# A measure obtained from masses of direct images

Let $f:X\to Y$ be a function between measurable spaces and let $\mu$ be a measure on $Y$. If $f$ is injective and the image of each measurable subset of $X$ is $\mu$-null-measurable (equal to a measurable set up to a null set), the pullback is the measure on $X$ assigning a measurable $S$ the mass $\mu(f(S))$. If either test fails, Mathlib defines the pullback to be the zero measure. For zero $\mu$ or empty $X$ the result is zero as well. Measurability of $f$ is not part of these tests.

Source: Mathlib, [`MeasureTheory.Measure.comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Comap.lean#L67 "MeasureTheory.Measure.comap").
