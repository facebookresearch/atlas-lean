# Sum of squares of a contrast

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses $y_{i1}, \dots, y_{in_i}$ with [group mean](../group-mean.md) $\bar y_{i\bullet} = \frac{1}{n_i}\sum_{j=1}^{n_i} y_{ij}$. The sum of squares of a [contrast](contrast.md) $w = (w_1, \dots, w_g)$, a vector with $\sum_i w_i = 0$, is

$$SS_w = \frac{\Big(\sum_{i=1}^g w_i\bar y_{i\bullet}\Big)^2}{\sum_{i=1}^g w_i^2/n_i}.$$

The page assumes $w \ne 0$, so that the denominator is positive.

## Remarks

The source's claims beyond the statement above. Oehlert assigns the sum of squares of a contrast one degree of freedom (§4.2, p. 69); scaling the coefficients of a contrast by a nonzero constant, for example replacing $(-1, .5, .5)$ by $(2, -1, -1)$, does not change its sum of squares (§4.2, p. 69).

## Depends on

- [Contrast in group means](contrast.md)
- [Group mean of observations](../group-mean.md)

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=89), W. H. Freeman, 2000, §4.2, p. 69 (read in the author's 2010 PDF, whose page numbers are used).
