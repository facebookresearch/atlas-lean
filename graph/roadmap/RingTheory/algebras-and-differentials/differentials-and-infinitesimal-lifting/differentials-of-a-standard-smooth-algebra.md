# Differentials of a standard smooth algebra

Let $S = R[x_1, \ldots, x_n]/(f_1, \ldots, f_c) = R[x_1, \ldots, x_n]/I$ be a [standard smooth algebra](standard-smooth-algebra.md), where $I = (f_1, \ldots, f_c)$ and $n$ and $c$ are nonnegative integers. Then the $S$-module [$\Omega_{S/R}$](module-of-kahler-differentials.md) is [free](../../../LinearAlgebra/bases-and-dimension/free-module.md) on $\text{d}x_{c+1}, \ldots, \text{d}x_n$.

## Depends on

- [Standard smooth algebra](standard-smooth-algebra.md)
- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

None.

## Expansion

- Prove that for a ring map $R\to S$ and a surjection $S\to S'$ of $R$-algebras with kernel $I$ there is an exact sequence $I/I^2\to\Omega_{S/R}\otimes_SS'\to\Omega_{S'/R}\to0$ sending $f\in I$ to $\mathrm df\otimes1$ (The Stacks project authors, 2026, Tag 00RU).
- Prove that $\Omega_{R[x_1,\ldots,x_n]/R}$ is a free $R[x_1,\ldots,x_n]$-module with basis $\mathrm dx_1,\ldots,\mathrm dx_n$ (The Stacks project authors, 2026, Tag 00RX).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137, Lemma 10.137.6, <https://stacks.math.columbia.edu/tag/00T7>.
