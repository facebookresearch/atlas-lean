# Definability of natural numbers over the real field gives a reduction of second-order arithmetic

Let $\mathcal L$ be a many-sorted first-order language containing a scalar sort $R$, constants $0,1:R$, and functions $+,\cdot:R\times R\to R$. Let $\mathcal C$ be a class of $\mathcal L$-structures in which this sort and these symbols have their usual interpretations in the real field. Write $T$ for the set of $\mathcal L$-sentences true in every member of $\mathcal C$.

Suppose there is an $\mathcal L$-formula $\nu(x)$ with exactly one free variable, of sort $R$, and a structure $M\in\mathcal C$ such that, for every real scalar $r$,

$$
M\models\nu(r)\quad\Longleftrightarrow\quad r\in\{0,1,2,\ldots\}.
$$

Then there is a primitive recursive reduction of $\mathrm{TA}^2$ to $T$. The definability hypothesis is required in one member $M$ of the class.

Here $\mathrm{TA}^2$ is the set of sentences true in standard second-order arithmetic: number variables range over $\mathbb N=\{0,1,2,\ldots\}$ and set variables range over its full power set. A primitive recursive reduction is a primitive recursive map on sentence codes for which membership in the source set is equivalent to membership of the image in the target set.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- The source's proof of Theorem 2.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 2, in the section containing the general reduction tools, Theorems 2–3.
