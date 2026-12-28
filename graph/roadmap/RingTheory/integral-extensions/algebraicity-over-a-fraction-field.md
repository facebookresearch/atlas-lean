# Algebraicity over a domain and its fraction field

Let $S$ be an integral domain and $L$ a field of fractions of $S$. Let $C$ be a commutative ring with identity and compatible $S$- and $L$-algebra structures: the map $S\to C$ is the composite through $L$. For any $z\in C$,

$$
z\text{ is algebraic over } S\quad\Longleftrightarrow\quad z\text{ is algebraic over } L.
$$

Algebraicity over either coefficient ring asks for a nonzero polynomial over that ring vanishing at $z$, not necessarily a monic one.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsFractionRing.isAlgebraic_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L146 "IsFractionRing.isAlgebraic_iff") and [`IsAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Defs.lean#L45 "IsAlgebraic").
