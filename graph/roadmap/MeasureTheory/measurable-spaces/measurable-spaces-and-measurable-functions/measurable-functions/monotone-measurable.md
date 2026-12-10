# Measurability of nondecreasing functions

Let $X$ and $Y$ be linearly ordered sets. Equip $X$ with a topology for which $\{(x,x'):x\le x'\}$ is closed in $X\times X$ and a σ-algebra containing the open sets. Equip $Y$ with its second-countable order topology and its Borel σ-algebra. A function $f:X\to Y$ satisfying $f(x)\le f(x')$ whenever $x\le x'$ is measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, result 2.43, p. 34, on a Borel subset of the real line with real codomain; the stated order-closed domain and ordered codomain are from Mathlib.
- [Mathlib, `Monotone.measurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L870-L876).
