# The hooked-square code of a list of dominoes

To a list of dominoes with nonempty words, Moczurad's reduction of the Post correspondence problem assigns finitely many directed figures over a one-letter alphabet, built from directed hooked squares whose hooks spell the top words in an x-part and the bottom words in a y-part.

Let $A = \{a_1, \dots, a_p\}$ be a finite alphabet and let $P$ be a list of $k$ [dominoes](../../post-correspondence-problem/domino.md) $(u_1, v_1), \dots, (u_k, v_k)$ over $A$ with [nonempty words](../../post-correspondence-problem/nonempty-words.md). Let $H$ be a set of $h = 5k + p + 7$ distinct symbols, namely

$$
x_i,\ y_i,\ e_{x_i},\ e_{y_i},\ I_i \quad (1 \le i \le k), \qquad a_1, \dots, a_p, \qquad x,\ y,\ x',\ y',\ b_x,\ b_y,\ e,
$$

where $x_i$ and $y_i$ are symbols attached to the $i$-th domino, not words. Number the symbols in the order listed, so that $x_i$, $y_i$, $e_{x_i}$, $e_{y_i}$ and $I_i$ receive $5i - 4$, $5i - 3$, $5i - 2$, $5i - 1$ and $5i$, the letter $a_j$ receives $5k + j$, and $x$, $y$, $x'$, $y'$, $b_x$, $b_y$ and $e$ receive $5k + p + 1, \dots, 5k + p + 7 = h$; each symbol is read as its number. The source allows any bijection from $H$ onto $\{1, \dots, h\}$. For $l_N, l_E, l_S, l_W \in H$ and sides $d, d' \in \{N, E, S, W\}$, write $\mathrm{DHS}(l_N, l_E, l_S, l_W)^{d}_{d'}$ for the [directed hooked square](directed-hooked-squares.md) $\mathrm{DHS}_h(l_N, l_E, l_S, l_W)^{d}_{d'}$: its hooks on the north, east, south and west sides have heights $l_N$, $l_E$, $l_S$ and $l_W$, it starts on the side $d$ and it ends on the side $d'$.

**The x-part.** For each $i$, write $u_i = c_1 c_2 \cdots c_r$ with letters $c_1, \dots, c_r \in A$, so $r \ge 1$. The x-part $X_x(P)$ consists of the following figures.

- For each $i$, three *basic figures*, each a catenation $Q_1 \circ Q_2 \circ \cdots \circ Q_r$ of $r$ directed hooked squares, which is defined:
    - the *begin figure*, with $Q_1 = \mathrm{DHS}(c_1, x', b_x, I_i)^W_E$ and $Q_t = \mathrm{DHS}(c_t, x', x, x')^W_E$ for $2 \le t \le r$;
    - the *middle figure*, with $Q_1 = \mathrm{DHS}(c_1, x', x_i, x')^W_E$ and $Q_t = \mathrm{DHS}(c_t, x', x, x')^W_E$ for $2 \le t \le r$;
    - the *end figure*, with $Q_t = \mathrm{DHS}(c_t, x', x, x')^W_E$ for $1 \le t \le r - 1$ and $Q_r = \mathrm{DHS}(c_r, e, e_{x_i}, x')^W_S$.
- For each $i$, sixteen *annex figures*, each a single directed hooked square:
    - $\mathrm{DHS}(x_i, x, x_i, x)^W_E$, $\mathrm{DHS}(x_i, x, x_i, x)^E_W$, $\mathrm{DHS}(e_{x_i}, e, e_{x_i}, x)^N_W$ and $\mathrm{DHS}(e_{x_i}, e, e_{x_i}, x)^W_S$;
    - $\mathrm{DHS}(x_i, x, x, x_i)^W_E$, $\mathrm{DHS}(x_i, x, x, x_i)^E_W$, $\mathrm{DHS}(e_{x_i}, e, e, e_{x_i})^N_W$ and $\mathrm{DHS}(e_{x_i}, e, e, e_{x_i})^W_S$;
    - $\mathrm{DHS}(x, x_i, x, x_i)^W_E$, $\mathrm{DHS}(x, x_i, x, x_i)^E_W$, $\mathrm{DHS}(x, e_{x_i}, e, e_{x_i})^W_E$ and $\mathrm{DHS}(x, e_{x_i}, e, e_{x_i})^E_W$;
    - $\mathrm{DHS}(b_x, x_i, b_x, I_i)^E_S$, $\mathrm{DHS}(b_x, x_i, b_x, I_i)^N_E$, $\mathrm{DHS}(b_x, e_{x_i}, e, I_i)^E_S$ and $\mathrm{DHS}(b_x, e_{x_i}, e, I_i)^N_E$.
- Once, not for each $i$, the two annex figures $\mathrm{DHS}(x, x, x, x)^W_E$ and $\mathrm{DHS}(x, x, x, x)^E_W$.

**The y-part and the code.** The y-part $X_y(P)$ is defined in the same way from the bottom words, with $v_i$ in place of $u_i$ and the symbols $y$, $y'$, $y_i$, $e_{y_i}$ and $b_y$ in place of $x$, $x'$, $x_i$, $e_{x_i}$ and $b_x$; the letters of $A$ and the symbols $I_i$ and $e$ are the same in both parts. The *hooked-square code* of $P$ is the set $X(P) = X_x(P) \cup X_y(P)$ of [directed figures](directed-figures-and-decipherable-directed-figur.md) over $\{a\}$, taken up to translation and catenated without merging.

## Depends on

- [Directed hooked squares](directed-hooked-squares.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: the proof of Theorem 4 (Section 4.2), with the instances of the Post correspondence problem, the set $H$ and the basic figures (Fig. 8) on p. 19, the annex figures (Fig. 9) on p. 20, and the y-part and the set of all these figures on p. 19. The source writes $x_i$ and $y_i$ both for the words of the $i$-th pair and for the symbols attached to it; this page writes $u_i$ and $v_i$ for the words. Fig. 8 labels the south hooks of the squares that carry no information $x'$; Figs. 10 and 11 and the tilings of Lemma 1's proof use $x$, which this page follows. Figs. 10 and 11 put the hook $x_i$ of a middle figure under its last square, while Fig. 8 and the text of Lemma 1's proof put it under the first square, as this page does.
