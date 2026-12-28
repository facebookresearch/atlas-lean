# The representation of finite GL₂ induced from two diagonal characters

Let $F$ be a field and $G=\mathrm{GL}_2(F)$; in this topic $F=\mathbb{F}_q$ is a finite field of odd order. Let $B\le G$ consist of the upper triangular matrices. Given homomorphisms $\alpha,\beta\colon F^\times\to\mathbb C^\times$, define the complex $G$-representation

$$
V_{\alpha,\beta}=\operatorname{Ind}_B^G\mathbb C_\lambda,\qquad
\lambda\!\begin{pmatrix}a&b\\0&d\end{pmatrix}=\alpha(a)\beta(d).
$$

Here $\mathbb C_\lambda$ is the line on which $h\in B$ acts by multiplication by $\lambda(h)$, and $\operatorname{Ind}_B^G$ is the [coinduced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md) along the inclusion $B\to G$: the space of functions $f\colon G\to\mathbb C$ with $f(hg)=\lambda(h)f(g)$ for $h\in B$ and $g\in G$, on which $G$ acts by right translation, $(x\cdot f)(g)=f(gx)$.

## Sources

- P. Etingof et al., *Introduction to representation theory*, §5.25.3, before Theorem 5.25.2, pp. 138–139.
- A. Prasad, [*Representations of $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{SL}_2(\mathbb F_q)$, and some remarks about $\mathrm{GL}_n(\mathbb F_q)$*](https://arxiv.org/pdf/0712.4051v1), §2.3, (2.2), p. 8, and the definition preceding Proposition 2.6, p. 9.
