# Measurability of nondecreasing functions

Let $X$ and $Y$ be linearly ordered topological spaces. On $X$, assume the order relation $\{(x,x\prime):x\le x\prime\}$ is closed in $X\times X$ and the σ-algebra contains every open set. Equip $Y$ with its second-countable order topology and Borel σ-algebra. A function $f:X\to Y$ satisfying $f(x)\le f(x\prime)$ whenever $x\le x\prime$ is measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, result 2.43, p. 34, on a Borel subset of the real line with real codomain; the stated order-closed domain and ordered codomain are from Mathlib.
- [Mathlib, `Monotone.measurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L870-L876).
