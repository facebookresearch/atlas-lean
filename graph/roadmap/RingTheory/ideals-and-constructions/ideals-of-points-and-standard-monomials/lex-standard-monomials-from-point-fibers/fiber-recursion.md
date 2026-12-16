# The staircase assigned to a finite set of rational points

Let $k$ be a field and $A$ a nonempty finite set of distinct points of $k^n$, $n\ge1$. Construct a staircase $D(A)$ recursively. In one variable take $D(A)=\{0,\ldots,|A|-1\}$. In higher dimension, let $C$ be the set of first coordinates of points in $A$, and for each $c\in C$ form

$$A_c=\{(a_2,\ldots,a_n):(c,a_2,\ldots,a_n)\in A\}.$$

For a fixed tail exponent $\gamma$ let $s(\gamma)=\#\{c\in C:\gamma\in D(A_c)\}$. The exponents above that tail in $D(A)$ are precisely $(j,\gamma)$ with $0\le j<s(\gamma)$. Each fiber contributes one to the height if its staircase contains $\gamma$, regardless of how many other exponents are in that fiber staircase. This construction uses the first coordinate for slicing, with tail variables $X_2,\ldots,X_n$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Column heights of a finite staircase](columns.md)
- [Adding staircases by summing column heights](adding-columns.md)

## Proof depends on

- [Adding staircases by summing column heights](adding-columns.md)

## Expansion

Implement the induction on dimension and the sum of the fiber staircases in Lederer, §4, p. 8.

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §1, pp. 4–5; §3, finite-family sum, and §4, recursive definition, p. 8; §5, the set of contributing first coordinates, p. 9.
