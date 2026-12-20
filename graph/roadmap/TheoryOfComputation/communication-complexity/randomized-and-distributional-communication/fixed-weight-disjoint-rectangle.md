# Largest all-disjoint rectangle on the equal-weight slice

Both inputs are $k$-element subsets of a universe with $2m$ elements. The maximum number
of pairs in a rectangle consisting entirely of disjoint pairs is $\binom mk^2$. A rectangle
is a product of two input families, either possibly empty. The bound is attained by taking
all $k$-subsets of one half for the rows and of its complement for the columns, including
when $k>m$ and the maximum is zero.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
