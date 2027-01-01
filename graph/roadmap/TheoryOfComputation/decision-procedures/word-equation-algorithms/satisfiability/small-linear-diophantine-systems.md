# Small linear Diophantine systems for a word equation

Fix a word equation $U=V$. Let $k_X$ count the occurrences of the variable $X$ on both sides together, and let $c$ count the occurrences of letters, not variables. For each occurring $X$ allow two arithmetic unknowns $x_X,y_X$ ranging over the natural numbers.

A finite indexed family of linear expressions is **small** relative to $U=V$ if each expression is a nonempty sum of positive integer constants and positive integer multiples of the allowed unknowns, subject to these limits:

- For each $X$, the coefficients of $x_X$ sum to at most $k_X$ across the family. The same bound holds separately for $y_X$.
- All constant terms together sum to at most $c$.

An absent term contributes zero. The family may be empty.

A **small linear Diophantine system** relative to $U=V$ consists of equalities between members of such a family and a set of lower bounds of the form $z\ge 1$ on allowed unknowns $z$. Each indexed member may serve as an equality side at most twice in total. This counts uses of a member, not uses of all members with the same numerical value.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §4, p. 13, definitions before Lemma 12; p. 16, Algorithm 9 and proof of Lemma 15 (uses of indexed expressions).
