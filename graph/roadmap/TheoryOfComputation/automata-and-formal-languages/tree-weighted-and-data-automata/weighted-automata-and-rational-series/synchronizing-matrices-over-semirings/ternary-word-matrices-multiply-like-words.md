# The ternary word matrices multiply like the words

The $2 \times 2$ matrices that record the length of a binary word and its ternary value multiply as the words concatenate, so products of the matrices of a correspondence instance, which are block-diagonal with lower-triangular blocks, accumulate the words of the chosen pairs.

**Theorem.** Let $\mathrm{int}$, $M$ and, for a list $P = ((u_1, v_1), \dots, (u_k, v_k))$ of dominoes over $\{0, 1\}$ with nonempty words, the matrices $A_1, \dots, A_k$ be as in [the six-by-six matrices of a fixed-first-pair instance](six-by-six-matrices-of-a-fixed-first-pair-instance.md). For all words $u, v$ over $\{0, 1\}$,

$$
\mathrm{int}(uv) = 3^{|v|}\, \mathrm{int}(u) + \mathrm{int}(v) \qquad \text{and} \qquad M(u)\, M(v) = M(uv) ,
$$

so $w \mapsto M(w)$ is a homomorphism from the monoid of words under concatenation to $\mathbb{N}^{2 \times 2}$ under matrix multiplication. Consequently, for all $t \ge 0$ and indices $i_1, \dots, i_t \in \{1, \dots, k\}$,

$$
A_{i_1} \cdots A_{i_t} = \begin{pmatrix} M(u) & 0 & 0 \\ 0 & M(u) & 0 \\ 0 & 0 & M(v) \end{pmatrix}, \qquad u = u_{i_1} \cdots u_{i_t}, \quad v = v_{i_1} \cdots v_{i_t},
$$

the empty product ($t = 0$) being the identity matrix, with $u = v = \varepsilon$.

## Depends on

- [The six-by-six matrices of a correspondence instance with a fixed first pair](six-by-six-matrices-of-a-fixed-first-pair-instance.md)

## Proof depends on

None.

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: proof of Theorem 2, p. 308: "since $\mathrm{int}(uv) = 3^{|v|}\mathrm{int}(u) + \mathrm{int}(v)$, we get that $M(u)M(v) = M(uv)$", and the product $A_{i_2} \cdots A_{i_t}$ displayed there.
