# Testing measurability on open upper rays

Let $X$ be a measurable space. Give a linearly ordered set $Y$ its order topology, assumed second countable, and its Borel σ-algebra. If $f:X\to Y$ has measurable strict superlevel set $\{x\in X:a<f(x)\}$ for every $a\in Y$, then $f$ is measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, result 2.39, p. 32, when the target is the real line; the ordered-space version is in Mathlib.
- [Mathlib, `measurable_of_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L716-L719).
