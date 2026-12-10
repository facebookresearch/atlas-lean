# Composition of measurable maps

Given measurable spaces $X,Y,Z$, suppose the maps $f:X\to Y$ and $g:Y\to Z$ are measurable. Then $x\mapsto g(f(x))$ is measurable from $X$ to $Z$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, result 2.44, p. 34, for a measurable real function followed by a Borel real function defined on a set containing its range; the three-space form is in Mathlib.
- [Mathlib, `Measurable.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L523-L525).
