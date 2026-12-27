# Good solutions of a compatibility equation

Let $A,B$ be symmetric zero-one matrices of positive orders $m,n$. Fix either real arithmetic
or Boolean arithmetic (sum is OR and product is AND). Start with an $m\times n$ solution $X$
of $AX=XB$. In the real case it must be doubly stochastic: square, nonnegative, with row and
column sums one. In the Boolean case it must have no all-zero row or column.

Partition the row indices by connected components of the nonzero entries of $XX^{\mathsf T}$:
join indices whose matrix entry is nonzero. Partition the columns likewise using $X^{\mathsf T}X$.
The solution is **good** if the two partitions can be indexed as $(D_i)_{i\in I}$ and
$(D'_i)_{i\in I}$ so that:

- $X_{ab}>0$ for every $a\in D_i,b\in D'_i$, and $X_{ab}=0$ for $a\in D_i,b\in D'_j$ with $i\ne j$;
- for all $i,j\in I$, all $a\in D_i$ and all $b\in D'_i$, the sums
  $\sum_{a'\in D_j}A_{aa'}$ and $\sum_{b'\in D'_j}B_{bb'}$ have the same value, depending only on $i,j$;
- in the real case, $|D_i|=|D'_i|$ for every $i$.

The sums use the chosen arithmetic. A simultaneous good solution must be good for each
of the specified matrix equations with the same $X$.

## Depends on

- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)
- [Boolean isomorphism and the system B-ISO](boolean-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.3, Definition 4.7 and following paragraph, p. 18; Observation 3.4 and Definition 3.6, pp. 7–8; Definitions 3.14 and 3.17, pp. 12–13; partition equivalence, pp. 15–16 and 49.
