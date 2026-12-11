# Measurability of the factors of a nonempty rectangle

Let $(X,\mathcal S)$ and $(Y,\mathcal T)$ be measurable spaces. For $A\subseteq X$ and $B\subseteq Y$ with $A\times B\ne\varnothing$, one has $A\times B\in\mathcal S\otimes\mathcal T$ if and only if $A\in\mathcal S$ and $B\in\mathcal T$.

## Sources

- [Mathlib, `measurableSet_prod_of_nonempty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L480-L486).
- D. Penneys, [Ohio State Math 6211, *Products and Differentiation*](https://people.math.osu.edu/penneys.2/archive/6211/ProductsAndDifferentiation.pdf) (archived PDF of 10 December 2020), Definition 3.8.1, p. 67, and Proposition 3.9.3, p. 70: necessity follows by taking sections through a point of the rectangle.
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
