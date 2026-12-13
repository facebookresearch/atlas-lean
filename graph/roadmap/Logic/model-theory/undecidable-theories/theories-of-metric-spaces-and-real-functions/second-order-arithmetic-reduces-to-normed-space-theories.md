# Second-order arithmetic reduces to normed-space and Banach-space theories

The language has a scalar sort interpreted as the ordered field $(\mathbb R,+,\cdot,<,0,1)$ and a vector sort with vector addition, zero, scalar–vector multiplication, and a real-valued norm. A theory is the set of sentences true in every member of the indicated class of real spaces. A Banach space is a normed space complete for the metric induced by its norm. Dimension means algebraic dimension over $\mathbb R$.

Write $\mathrm{NS}$ for arbitrary normed spaces, $\mathrm{NS}_{\mathrm{fin}}$ for finite-dimensional normed spaces, $\mathrm{NS}_n$ for normed spaces of dimension exactly $n$, and $\mathrm{NS}_\infty$ for infinite-dimensional normed spaces. Write $\mathrm{BS}$ and $\mathrm{BS}_\infty$ for arbitrary and infinite-dimensional Banach spaces, respectively.

For each integer $n\ge2$, there is a primitive recursive reduction of $\mathrm{TA}^2$ to each of

$$
\mathrm{BS},\quad \mathrm{BS}_\infty,\quad
\mathrm{NS},\quad \mathrm{NS}_n,\quad
\mathrm{NS}_{\mathrm{fin}},\quad \mathrm{NS}_\infty.
$$

Here $\mathrm{TA}^2$ is the set of sentences true in standard second-order arithmetic: number variables range over $\mathbb N=\{0,1,2,\ldots\}$ and set variables range over its full power set. A primitive recursive reduction is a primitive recursive map on sentence codes for which membership in the source set is equivalent to membership of the image in the target set.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Definability of natural numbers over the real field gives a reduction of second-order arithmetic](definability-of-naturals-over-the-real-field.md)
- Source, Lemma 11(ii).
- Source, Lemma 12, used for $\mathrm{NS}_n$ with $n>2$, $\mathrm{BS}_\infty$, and $\mathrm{NS}_\infty$.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 13 and its proof, in the normed-space section containing Lemmas 11–12 and Theorem 13.
