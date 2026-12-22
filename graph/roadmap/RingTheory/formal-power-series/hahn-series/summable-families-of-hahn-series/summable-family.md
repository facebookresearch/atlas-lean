# Formal summability of a family of Hahn series

Let $\Gamma$ be a partially ordered set, $A$ a commutative additive monoid, and $I$ an index set. A family $(f_i)_{i\in I}$ of Hahn series with exponents in $\Gamma$ and coefficients in $A$ is **formally summable** when both of the following hold. Write $a_{i,\gamma}$ for the coefficient of $f_i$ at $\gamma$.

- The set $U=\bigcup_{i\in I}\{\gamma:a_{i,\gamma}\ne0\}$ is partially well-ordered: every sequence $(\gamma_n)_{n\in\mathbb N}$ in $U$ has indices $m<n$ with $\gamma_m\le\gamma_n$.
- At each fixed $\gamma\in\Gamma$, the set $\{i\in I:a_{i,\gamma}\ne0\}$ is finite.

The first condition concerns exponents across the entire family; the second concerns family members at one exponent.

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §2, Remark 2 and Proposition 3, p. 3, for the order convention; §3.1, p. 4, for the two support conditions with additive group coefficients. The formal declaration needs only a commutative additive monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L67 "HahnSeries.SummableFamily").
