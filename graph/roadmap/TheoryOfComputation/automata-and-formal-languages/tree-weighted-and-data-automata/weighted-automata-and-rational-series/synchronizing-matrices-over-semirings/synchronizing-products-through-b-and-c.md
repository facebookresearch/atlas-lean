# A synchronizable set of the six-by-six matrices has a synchronizing product beginning with B and ending with C

If the six-by-six matrices of a fixed-first-pair instance generate a synchronizing matrix at all, then they generate one of the form $B A_{i_2} \cdots A_{i_t} C$: it begins with $B$, continues with matrices $A_i$ only, which are block-diagonal with lower-triangular blocks, and ends with its only factor $C$.

**Theorem.** Let $P = ((u_1, v_1), \dots, (u_k, v_k))$ be a list of $k \ge 1$ dominoes over $\{0, 1\}$ with nonempty words, and let $\mathcal{M}_P = \{A_1, \dots, A_k, B, C\}$ be its set of $6 \times 6$ matrices over $\mathbb{N}$, as in [the six-by-six matrices of a fixed-first-pair instance](six-by-six-matrices-of-a-fixed-first-pair-instance.md). If $\mathcal{M}_P$ is [synchronizable](synchronizing-matrices-over-a-semiring.md), that is, some nonempty product of its members is synchronizing, then there are $t \ge 1$ and indices $i_2, \dots, i_t \in \{1, \dots, k\}$ such that

$$
B\, A_{i_2} \cdots A_{i_t}\, C
$$

is synchronizing; for $t = 1$ this product is $BC$.

## Depends on

- [The six-by-six matrices of a correspondence instance with a fixed first pair](six-by-six-matrices-of-a-fixed-first-pair-instance.md)
- [Synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)

## Proof depends on

- [The ternary word matrices multiply like the words](ternary-word-matrices-multiply-like-words.md)
- [The column of a product through B that ends with C](column-of-a-product-through-b-ending-in-c.md)

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: proof of Theorem 2, pp. 309–311: products of the matrices $A_i$ alone are not synchronizing; Claim A (a product $XC$ is zero outside its first column, which is the sum of the third and fifth columns of $X$); Claim B (if $XCY$ is synchronizing, so is $XC$); Claim C (with $\mathcal{A}$ the set of all products of the matrices $A_i$, the empty product included, which the source calls the matrix semigroup they generate, every member of $\mathcal{A}(B\mathcal{A})^n$ has the block form $\left(\begin{smallmatrix} X & nX & 0 \\ 0 & X & 0 \\ 0 & 0 & Y \end{smallmatrix}\right)$); the computation that such a matrix followed by $C$ is synchronizing only if $n = 1$; and the conclusion on p. 311 that a synchronizing product $A_{j_1} \cdots A_{j_\ell} B A_{i_2} \cdots A_{i_t} C$ has $\ell = 0$: "Hence if $\mathcal{M}$ is synchronizable then there exists a synchronizing product of the form $BA_{i_2}A_{i_3} \ldots A_{i_t}C$".
