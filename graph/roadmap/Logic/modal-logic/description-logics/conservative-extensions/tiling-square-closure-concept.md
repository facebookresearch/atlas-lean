# The square-closing concept in the domino reduction

Use the origin name $o$, roles $r_x,r_y$, and border names $\mathsf{right},\mathsf{top}$ of the geometric encoding. For a finite word $v=s_1\cdots s_k$ of roles, write $\exists v.D$ for $\exists s_1.\cdots\exists s_k.D$, with $\exists v.D=D$ for the empty word. For a word $w$ in $\{r_x,r_y\}^{*}$, let $w^{\leftarrow}$ be the word obtained by reversing its order and taking the inverse of each role, and let $|w|_r$ count occurrences of $r$. For positive integers $n,m$ used as step counts, the square-closing concept is

$$
\{o\}\sqcap\forall r_x^{n}.\mathsf{right}\sqcap\forall r_y^{m}.\mathsf{top}
\sqcap\bigwedge_{\substack{w\in\{r_x,r_y\}^{*}\\ |w|_{r_x}<n,\ |w|_{r_y}<m}}
\exists(w\,r_x\,r_y\,r_x^{-}\,r_y^{-}\,w^{\leftarrow}).\{o\}.
$$

Here juxtaposition concatenates role words, and $\forall r^{k}.D$ means $k$ nested universal restrictions along $r$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [Geometric axioms for the domino encoding](tiling-grid-geometry-axioms.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, Proceedings of IJCAI 2007, pp. 453–458, https://ijcai.org/proceedings/2007/0071.pdf, §4, p. 458, role-word witness construction immediately before Theorem 17.
