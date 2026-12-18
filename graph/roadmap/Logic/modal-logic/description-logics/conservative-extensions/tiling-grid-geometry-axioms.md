# Geometric axioms for the domino encoding

Fix an individual name $o$, distinct role names $r_x,r_y$, and four distinct concept names $\mathsf{right},\mathsf{left},\mathsf{top},\mathsf{bottom}$. The geometric part of the domino encoding is the ALCQIO TBox consisting of the origin inclusion $\{o\}\sqsubseteq\mathsf{left}\sqcap\mathsf{bottom}$, the functionality inclusions $\top\sqsubseteq(\leq 1\;r\;\top)$ for $r\in\{r_x,r_y,r_x^{-},r_y^{-}\}$, and the following two inclusions for each border triple $(B,s,t)$:

$$
B\sqsubseteq\neg\exists s.\top\sqcap\forall t.B\sqcap\forall t^{-}.B,
\qquad \neg B\sqsubseteq\exists s.\top.
$$

The triples are $(\mathsf{right},r_x,r_y)$, $(\mathsf{left},r_x^{-},r_y)$, $(\mathsf{top},r_y,r_x)$, and $(\mathsf{bottom},r_y^{-},r_x)$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, Proceedings of IJCAI 2007, pp. 453–458, https://ijcai.org/proceedings/2007/0071.pdf, §4, p. 458, functionality, boundary and origin clauses of the first TBox.
