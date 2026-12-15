# Orthogonal contrasts

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses. Two [contrasts](contrast.md) $w = (w_1, \dots, w_g)$ and $w^\star = (w^\star_1, \dots, w^\star_g)$ are *orthogonal* if

$$\sum_{i=1}^g \frac{w_iw^\star_i}{n_i} = 0.$$

Contrasts $w^{(1)}, \dots, w^{(q)}$ are *mutually orthogonal* if $w^{(k)}$ and $w^{(l)}$ are orthogonal whenever $k \ne l$.

## Remarks

The source's claims beyond the statement above. "If there are g treatments, you can find a set of g − 1 contrasts that are mutually orthogonal" (§4.3, p. 72); "The important feature of orthogonal contrasts applied to observed means is that they are independent (as random variables)" (§4.3, p. 72); for the claim that orthogonal contrasts "partition the between groups sum of squares" (§4.3, p. 72), see [Sums of squares of a complete set of orthogonal contrasts add to the between-group sum of squares](orthogonal-contrast-sums-of-squares-add-to-the-between-group-sum.md).

## Depends on

- [Contrast in group means](contrast.md)

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=91), W. H. Freeman, 2000, §4.3, pp. 71–72 (read in the author's 2010 PDF, whose page numbers are used).
