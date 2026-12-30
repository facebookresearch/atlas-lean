# Binary encoding of ordered finite structures

Let $\sigma$ be an ordered finite relational signature with the symbols $<, R_1, \dots, R_m$, of arities $2, r_1, \dots, r_m$, listed in a fixed order. Let $\mathfrak A$ be an [ordered finite structure](first-order-logic-on-finite-structures.md) with $n$ elements. The order identifies $A$ with $\{0, \dots, n - 1\}$ by the position of an element. The *encoding* $\operatorname{enc}(\mathfrak A)$ is the word over $\{0, 1\}$

$$
1^n\, 0\, \chi_1\, \chi_2 \cdots \chi_m ,
$$

where $\chi_j$ is the word of the $n^{r_j}$ bits that say for each tuple of $\{0, \dots, n - 1\}^{r_j}$, in lexicographic order, whether it belongs to $R_j^{\mathfrak A}$. Its length is $n + 1 + n^{r_1} + \dots + n^{r_m}$, a polynomial in $n$ that depends only on $\sigma$.

Two ordered structures have the same encoding if and only if they are isomorphic. So a Boolean query $\mathcal Q$ on ordered $\sigma$-structures corresponds to the language $\{\operatorname{enc}(\mathfrak A) : \mathfrak A \in \mathcal Q\}$ over $\{0, 1\}$, and a query is *computable* in a complexity class if this language belongs to it.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)

## Proof depends on

None.

## Expansion

First compare the encoding with the one in N. Immerman, *Descriptive Complexity* (Springer, 1999) (not read; unverified). A good expansion gives a page to the statement that the encoding determines an ordered structure up to isomorphism.

## Related topics

- [Encodings of a class of ordered graphs](../immerman-vardi-theorem/og-encodings.md), the case of ordered graphs.

## Sources

- The encoding is defined here, and its properties are derived here.
