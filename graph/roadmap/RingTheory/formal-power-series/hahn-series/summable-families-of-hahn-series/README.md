# Summable families of Hahn series

Let $\Gamma$ be a partially ordered set, $A$ a commutative additive monoid, and $I$ an index set. A family $(f_i)_{i\in I}$ of Hahn series with exponents in $\Gamma$ and coefficients in $A$ is **formally summable** when both of the following hold. Write $a_{i,\gamma}$ for the coefficient of $f_i$ at $\gamma$.

- The set $U=\bigcup_{i\in I}\{\gamma:a_{i,\gamma}\ne0\}$ is partially well-ordered: every sequence $(\gamma_n)_{n\in\mathbb N}$ in $U$ has indices $m<n$ with $\gamma_m\le\gamma_n$.
- At each fixed $\gamma\in\Gamma$, the set $\{i\in I:a_{i,\gamma}\ne0\}$ is finite.

The first condition concerns exponents across the entire family; the second concerns family members at one exponent.

## Idea

At each exponent only finitely many summands may contribute. The order condition on the union of the supports is what lets those coefficient sums assemble into a Hahn series, without imposing a topology on the coefficients.

Related reading: [Monoid algebra embedding into Hahn series as a semiring map](../finite-monoid-algebras-as-hahn-series/of-add-monoid-algebra-apply.md).

## Statements

- [Formal summability of a family of Hahn series](summable-family.md)
- [The formal sum from its coefficient slices](formal-sum.md)
- [The support of a formal sum lies in the union of the supports](support.md)
- [Formal summation agrees with summation over a finite family support](finite-families.md)
- [Formal summation preserves pointwise addition](addition.md)
- [Relabeling a summable Hahn family preserves its sum](reindexing.md)
- [A summable Hahn family indexed by pairs of factors](product-family.md)
- [The sum of pairwise Hahn products equals the product of formal sums](multiplying-sums.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §2, pp. 3–4 and §§3.1–3.2, pp. 4–6.
