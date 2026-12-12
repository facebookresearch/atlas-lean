# Matrix multiplication tensor rank is at most twice the multiplication-and-division count

Fix a field $F$ and natural sizes $a,b,c$. Let a finite straight-line program on the formal entries of an $a$-by-$b$ matrix and a $b$-by-$c$ matrix use registers for constants, inputs, sums, differences, products and quotients of earlier registers. Values lie in the fraction field of the polynomial ring in all matrix entries. A division is valid only if its denominator is a nonzero rational function. The specified output register for each product entry must equal its formal polynomial in that fraction field. This is not pointwise agreement on the ground field.

If $g$ is the number of multiplication and division gates together, then the tensor rank over $\overline F$ of the matrix multiplication coefficient tensor for this product is at most $2g$. In the cyclic wire order the tensor is indexed by $[a]\times[b]$, $[b]\times[c]$, $[c]\times[a]$, with coefficient one when their three indices agree cyclically and zero otherwise. Rank is the minimum number of outer products of three vectors summing to this coefficient tensor. The bound counts all product and quotient gates, not only nonscalar ones; it makes no absolute numerical claim such as a ceiling involving $n^{9/4}$ for finite $n$.

## Depends on

- [Tensor rank](tensor-rank.md)
- [Matrix multiplication tensor](matrix-multiplication-tensor.md)

## Proof depends on

- [Rank of bilinear forms is at most twice their multiplicative complexity](rank-at-most-twice-multiplicative-complexity.md)

## Proof sketch

Let $\overline F$ be the algebraic closure of $F$, an infinite field. Since $F(X) \subseteq \overline F(X)$ for the set $X$ of matrix entries, the program, read over $\overline F$, is still valid (a nonzero rational function over $F$ is nonzero over $\overline F$) and computes the same entries $z_{ik} = \sum_j x_{ij} y_{jk}$ of the product. Its sums, differences and constants cost nothing under the Ostrowski measure, and each of its $g$ products and quotients costs at most one. So the multiplicative complexity of these bilinear forms over $\overline F$ is at most $g$. By the [bound of rank by multiplicative complexity](rank-at-most-twice-multiplicative-complexity.md), their rank over $\overline F$ is at most $2g$. Their coefficient tensor, with the output index $(i, k)$ written as $(k, i)$ and the factors in the order $x$, $y$, output, is the matrix multiplication tensor in the cyclic wire order, and its rank is that rank.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Theorem 4.7 (rank at most twice the multiplicative complexity, over an infinite field), Section 2 (the model of computation over the field of rational functions) and Section 5, Lemma 5.3 and the computation that follows it (the matrix multiplication tensor and its cyclic symmetry).
- The Lean development cited before this expansion, outside this repository's checks and not a settling source: OpenAI, [Finite rank and product/quotient bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/CircuitRankSpecialization.lean#L25-L56), [Rational program cost and nonlinear gate count](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L20-L45), and [Values, validity and correctness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean#L63-L119).
