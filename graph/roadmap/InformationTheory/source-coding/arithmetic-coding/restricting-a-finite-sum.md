# Restricting a finite sum to a set containing the support

Let $I$ be a finite set and $S\subseteq I$ a subset with decidable membership.
Let $M$ be a commutative monoid written additively, with identity $0$.
Suppose $f:I\to M$ and $g:S\to M$ satisfy $f(i)=g(i)$ for every $i\in S$
and $f(i)=0$ for every $i\in I\setminus S$. Then

$$
\sum_{i\in I} f(i) = \sum_{i\in S} g(i),
$$

where an empty sum is $0$.

## Sources

- The Mathlib Community, *Mathlib*, [`Finset.sum_congr_set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L483-L490), the additive form of `Finset.prod_congr_set`.
