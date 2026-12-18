# Maddux’s composition identities in diagonal-free cylindric algebras

Let $n \ge 3$, let $\mathfrak{A} = (A, +, \cdot, -, 0, 1, c_0, \dots, c_{n-1})$ be an $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md), and let $e_0, e_1 \in A$ satisfy $c_0 e_0 = e_0$ and $c_1 e_1 = e_1$. Define a binary operation $;$ on $A$ by

$$
x ; y = c_2\bigl(c_1(e_0 \cdot c_2 x) \cdot c_0(e_1 \cdot c_2 y)\bigr) \qquad (x, y \in A).
$$

Then, for all $x, y, z, w \in A$:

1. $c_1(x ; y) = x ; c_1 y$;
2. $x ; c_1 y = c_1\bigl(c_2 x \cdot c_0 c_2(e_0 \cdot e_1 \cdot c_2 c_1 y)\bigr)$;
3. $(x ; y) ; c_1 z = x ; (y ; c_1 z)$;
4. $((x ; y) ; z) ; c_1 w = (x ; (y ; z)) ; c_1 w$.

## Remarks

The source's claims beyond the statement above. Maddux states the lemma for every $\mathfrak{A} \in \mathrm{CA}_\alpha \cup \mathrm{Df}_\alpha$ with $3 \le \alpha$ and derives (i)–(iv) from the hypothesis (a), $c_0 e_0 = e_0$ and $c_1 e_1 = e_1$, and the identities (b)–(d), $c_k c_k x = c_k x$, $c_k(x \cdot c_k y) = c_k x \cdot c_k y$ and $c_k c_l x = c_l c_k x$ for $k, l < 3$ (p. 312). The page states the diagonal-free case of finite dimension.

## Depends on

- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)

## Proof depends on

- [Three identities of diagonal-free cylindric algebras](basic-identities-of-df-algebras.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 312–313 (the lemma and its proof).
