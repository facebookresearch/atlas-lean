# The column of a product through B that ends with C

A product of the six-by-six matrices of a fixed-first-pair instance that uses $B$ once and ends with $C$ is zero outside its first column, and the entries of that column are given by the words that the product accumulates before and after $B$.

**Theorem.** Let $P = ((u_1, v_1), \dots, (u_k, v_k))$ be a list of $k \ge 1$ dominoes over $\{0, 1\}$ with nonempty words, and let $\mathrm{int}$ and the matrices $A_1, \dots, A_k, B, C$ be as in [the six-by-six matrices of a fixed-first-pair instance](six-by-six-matrices-of-a-fixed-first-pair-instance.md). Let $\ell \ge 0$ and $t \ge 1$, let $j_1, \dots, j_\ell$ and $i_2, \dots, i_t$ be indices in $\{1, \dots, k\}$, and put

$$
u' = u_{j_1} \cdots u_{j_\ell}, \quad v' = v_{j_1} \cdots v_{j_\ell}, \quad a = \mathrm{int}(u_1 u_{i_2} \cdots u_{i_t}), \quad b = \mathrm{int}(v_1 v_{i_2} \cdots v_{i_t}) ,
$$

where $u' = v' = \varepsilon$ when $\ell = 0$, and $a = \mathrm{int}(u_1)$, $b = \mathrm{int}(v_1)$ when $t = 1$. Then every column of

$$
X = A_{j_1} \cdots A_{j_\ell}\, B\, A_{i_2} \cdots A_{i_t}\, C
$$

other than the first is zero, and its first column is

$$
\bigl(3^{|u'|} a,\ (\mathrm{int}(u') + 1)\, a,\ 3^{|u'|} a,\ (\mathrm{int}(u') + 1)\, a,\ 3^{|v'|} b,\ (\mathrm{int}(v') + 1)\, b\bigr)^{\mathsf{T}} .
$$

In particular, for $\ell = 0$ the first column of $B A_{i_2} \cdots A_{i_t} C$ is $(a, a, a, a, b, b)^{\mathsf{T}}$.

## Depends on

- [The six-by-six matrices of a correspondence instance with a fixed first pair](six-by-six-matrices-of-a-fixed-first-pair-instance.md)

## Proof depends on

- [The ternary word matrices multiply like the words](ternary-word-matrices-multiply-like-words.md)

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: proof of Theorem 2, pp. 308–309 (the products $B A_{i_2} \cdots A_{i_t}$ and $B A_{i_2} \cdots A_{i_t} C$) and pp. 310–311 (the product $A_{j_1} \cdots A_{j_\ell} B A_{i_2} \cdots A_{i_t} C$ and its first column).
