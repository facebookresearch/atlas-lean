# The fundamental cone of the unit action

Let $K$ be a number field of degree $n$, and let $x_w$ range over its real and complex place coordinates. Write $m_w=1$ at a real place and $m_w=2$ at a complex place, and set $N(x)=\prod_w |x_w|^{m_w}$. The fundamental cone consists of tuples with $N(x)\ne0$ satisfying the following condition. Omit the distinguished place used for the logarithmic unit lattice and form the vector with entries $m_w(\log|x_w|-\log N(x)/n)$ at the remaining places. All its coefficients in the chosen basis of the logarithmic unit lattice must belong to $[0,1)$.

## Idea

Subtracting the logarithmic mean separates overall scale from relative sizes. The half-open coefficient intervals select one translate of a fundamental cell.

## Statements

- [A half-open unit lattice cell in logarithmic coordinates](a-half-open-unit-lattice-cell-in-logarithmic-coo.md) — `NumberField.mixedEmbedding.fundamentalCone`.

## In Mathlib

- [The part of the fundamental cone with multiplicative norm at most one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/NormLeOne.lean#L165 "NumberField.mixedEmbedding.fundamentalCone.normLeOne")
