# Small linear Diophantine systems for a word equation

Let $n_v$ count the variable occurrences on both sides of a word equation $U=V$. Jeż calls a family of linear expressions **small** relative to $U=V$ when it satisfies the following bounds:

- Its parameters are $x_X$ or $y_X$ for variables $X$ of the equation. The coefficients and constant terms that occur are positive integers.
- If $X$ occurs $k$ times in $UV$, the sum of the coefficients of $x_X$ over the family is at most $k$. The same bound holds separately for $y_X$.
- The sum of all constant terms is at most $|U|+|V|-n_v$, the number of letter occurrences.

A **small linear Diophantine system** has equalities whose sides come from such a family, with each indexed expression used at most twice. Its only inequalities are positivity constraints $z\geq 1$ on parameters. The unknowns take natural-number values.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §4, “Arithmetic expressions,” definitions preceding Lemma 12.
