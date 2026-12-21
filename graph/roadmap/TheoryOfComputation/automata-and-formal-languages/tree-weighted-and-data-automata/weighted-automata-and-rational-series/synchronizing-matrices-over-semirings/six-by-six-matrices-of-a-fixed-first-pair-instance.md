# The six-by-six matrices of a correspondence instance with a fixed first pair

Iván's construction turns a list of pairs of nonempty binary words into a finite set of $6 \times 6$ matrices over the natural numbers, built from $2 \times 2$ matrices that record the length of a word and its value as a ternary number.

**Definition.** For a word $w = a_{m-1} \cdots a_1 a_0$ over the alphabet $\{0, 1\}$, with first letter $a_{m-1}$ and length $|w| = m \ge 0$, let

$$
\mathrm{int}(w) = \sum_{i=0}^{m-1} a_i\, 3^i ,
$$

its value when read as a number in base $3$ with the digits $0$ and $1$; the empty word $\varepsilon$ has $\mathrm{int}(\varepsilon) = 0$. Let

$$
M(w) = \begin{pmatrix} 3^{|w|} & 0 \\ \mathrm{int}(w) & 1 \end{pmatrix} \in \mathbb{N}^{2 \times 2} ,
$$

so that $M(\varepsilon)$ is the identity matrix.

Let $P = ((u_1, v_1), \dots, (u_k, v_k))$, with $k \ge 1$, be a list of [dominoes](../../../../undecidable-problems/post-correspondence-problem/domino.md) over $\{0, 1\}$ with [nonempty words](../../../../undecidable-problems/post-correspondence-problem/nonempty-words.md). Its matrices are the following $6 \times 6$ matrices over $\mathbb{N}$, written in $2 \times 2$ blocks:

$$
A_i = \begin{pmatrix} M(u_i) & 0 & 0 \\ 0 & M(u_i) & 0 \\ 0 & 0 & M(v_i) \end{pmatrix} \quad (1 \le i \le k), \qquad B = \begin{pmatrix} U_1 & U_1 & 0 \\ 0 & U_1 & 0 \\ 0 & 0 & V_1 \end{pmatrix},
$$

where

$$
U_1 = \begin{pmatrix} \mathrm{int}(u_1) & 1 \\ \mathrm{int}(u_1) & 1 \end{pmatrix}, \qquad V_1 = \begin{pmatrix} \mathrm{int}(v_1) & 1 \\ \mathrm{int}(v_1) & 1 \end{pmatrix},
$$

and the matrix $C$ whose only nonzero entries are $C_{3,1} = C_{5,1} = 1$. The construction assigns to $P$ the set $\mathcal{M}_P = \{A_1, \dots, A_k, B, C\}$. Only $B$ depends on which pair of $P$ comes first.

## Depends on

- [Domino (Post correspondence problem)](../../../../undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: proof of Theorem 2, p. 308 ($\mathrm{int}$ and the matrices $M(u)$, $A_i$, $B$ and $C$) and p. 310 (the blocks $U_1$ and $V_1$).
