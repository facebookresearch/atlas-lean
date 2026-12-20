# Matrix multiplication tensor rank is at most twice the multiplication-and-division count

Fix a field $F$ and natural sizes $a, b, c$, and let $X$ consist of the formal entries $x_{ij}$ of an $a$-by-$b$ matrix and $y_{jk}$ of a $b$-by-$c$ matrix. Let a valid [straight-line program with division](straight-line-programs-with-division.md) over $F$ on $X$ compute the entries $z_{ik} = \sum_j x_{ij} y_{jk}$ of the product, as an identity of rational functions and not of functions on the ground field, and let $g$ be its product-and-quotient count.

Then the [trilinear rank](trilinear-rank.md) over the algebraic closure $\overline F$ of $F$ of the [matrix multiplication tensor](matrix-multiplication-tensor.md) for $m = a$, $n = b$, $p = c$ is at most $2g$. The bound counts all product and quotient gates, not only nonscalar ones.

## Depends on

- [Straight-line programs with division and their product-and-quotient count](straight-line-programs-with-division.md)
- [Trilinear rank](trilinear-rank.md)
- [Matrix multiplication tensor](matrix-multiplication-tensor.md)

## Proof depends on

- [Multiplicative complexity of rational functions (Ostrowski measure)](multiplicative-complexity-under-the-ostrowski-measure.md)
- [Rank of bilinear forms is at most twice their multiplicative complexity](rank-at-most-twice-multiplicative-complexity.md)

## Proof sketch

Let $\overline F$ be the algebraic closure of $F$, an infinite field. Since $F(X) \subseteq \overline F(X)$, the program, read over $\overline F$, is still valid (a nonzero rational function over $F$ is nonzero over $\overline F$) and computes the same entries $z_{ik} = \sum_j x_{ij} y_{jk}$ of the product. Its sums, differences and constants cost nothing under the [Ostrowski measure](multiplicative-complexity-under-the-ostrowski-measure.md), and each of its $g$ products and quotients costs at most one. So the multiplicative complexity of these bilinear forms over $\overline F$ is at most $g$. By the [bound of rank by multiplicative complexity](rank-at-most-twice-multiplicative-complexity.md), their rank over $\overline F$ is at most $2g$. Their coefficient tensor, with the output index $(i, k)$ written as $(k, i)$ and the factors in the order $x$, $y$, output, is the matrix multiplication tensor for $m = a$, $n = b$, $p = c$. Rank is unchanged when the three factors of a tensor are permuted (Bläser, Lemma 5.3) or the slices of a factor are relabelled (the remark after Lemma 5.3), so the tensor's rank is that rank.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Theorem 4.7 (rank at most twice the multiplicative complexity, over an infinite field), Section 2 (the model of computation over the field of rational functions) and Section 5, Lemma 5.3 and the remark following it (rank under permuting the factors and relabelling slices) and the computation that follows them (the matrix multiplication tensor and its cyclic symmetry).
- OpenAI, [Finite rank and product/quotient bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/CircuitRankSpecialization.lean#L25-L56), [Rational program cost and nonlinear gate count](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L20-L45) and [Values, validity and correctness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L63-L119) (a Lean development outside this repository's checks; not a settling source).
