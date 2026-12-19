# Definability of natural numbers and real multiplication gives an additive reduction

Let $\mathcal L$ be a many-sorted first-order language containing a scalar sort $R$, addition $+:R\times R\to R$, order $<$ on $R$, and a constant $1:R$. Let $\mathcal C$ be a class of $\mathcal L$-structures in which these have their intended interpretations as the real ordered additive group with distinguished positive constant $1$. Let $T$ be the set of $\mathcal L$-sentences true in every member of $\mathcal C$.

Suppose $\nu(x)$ has exactly one free scalar variable and $\mu(x,y,z)$ has exactly the three indicated free scalar variables. Suppose there is a single structure $M\in\mathcal C$ in which $\nu$ defines $\mathbb N=\{0,1,2,\ldots\}$ with the intended interpretation of $1$, and $\mu$ defines multiplication on all real scalars:

$$
M\models\mu(r,s,t)\quad\Longleftrightarrow\quad t=r\cdot s
\qquad(r,s,t\in\mathbb R).
$$

Then there is a primitive recursive reduction of $\mathrm{TA}^2$ to $T$. Both definability conditions hold in the same witnessing structure.

Here $\mathrm{TA}^2$ is the set of sentences true in standard second-order arithmetic: number variables range over $\mathbb N=\{0,1,2,\ldots\}$ and set variables range over its full power set. A primitive recursive reduction is a primitive recursive map on sentence codes for which membership in the source set is equivalent to membership of the image in the target set.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- The source's proof of Theorem 3.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 3, in the section containing the general reduction tools, Theorems 2–3.
