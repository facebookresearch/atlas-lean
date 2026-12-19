# Contrast in group means

Let $g \ge 1$. A *contrast* in treatment means or effects $\mu_1, \dots, \mu_g$ is a linear combination

$$w(\{\mu_i\}) = \sum_{i=1}^g w_i\mu_i$$

whose coefficients $w = (w_1, \dots, w_g) \in \mathbb R^g$ satisfy $\sum_{i=1}^g w_i = 0$. The coefficient vector $w$ is also called a contrast. In a one-way layout in which group $i$ has $n_i \ge 1$ responses $y_{i1}, \dots, y_{in_i}$, with [group means](../group-mean.md) $\bar y_{i\bullet} = \frac{1}{n_i}\sum_{j=1}^{n_i} y_{ij}$, the contrast $w$ in the observed group means is $w(\{\bar y_{i\bullet}\}) = \sum_{i=1}^g w_i\bar y_{i\bullet}$.

## Depends on

- [Group mean of observations](../group-mean.md)

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=86), W. H. Freeman, 2000, §4.1, p. 66 (read in the author's 2010 PDF, whose page numbers are used).
