# Second-order arithmetic reduces to additive normed-space and Banach-space theories

The additive normed-space language has a scalar sort interpreted as $(\mathbb R,+,<,0,1)$ and a vector sort with vector addition, zero, scalar–vector multiplication, and a real-valued norm. It omits scalar–scalar multiplication and retains scalar–vector multiplication. A theory consists of the sentences true in every member of its indicated class of real spaces. A Banach space is a normed space complete for its norm metric; dimension is algebraic dimension over $\mathbb R$.

Use $\mathrm{NS}_+$, $\mathrm{NS}_{\mathrm{fin},+}$, $\mathrm{NS}_{n,+}$, and $\mathrm{NS}_{\infty,+}$ for the additive theories of arbitrary, finite-dimensional, exactly $n$-dimensional, and infinite-dimensional normed spaces. Use $\mathrm{BS}_+$ and $\mathrm{BS}_{\infty,+}$ for the additive theories of arbitrary and infinite-dimensional Banach spaces.

For every integer $n\ge2$, there is a primitive recursive reduction of $\mathrm{TA}^2$ to each of

$$
\mathrm{BS}_+,\quad \mathrm{BS}_{\infty,+},\quad
\mathrm{NS}_+,\quad \mathrm{NS}_{n,+},\quad
\mathrm{NS}_{\mathrm{fin},+},\quad \mathrm{NS}_{\infty,+}.
$$

Here $\mathrm{TA}^2$ is the set of sentences true in standard second-order arithmetic: number variables range over $\mathbb N=\{0,1,2,\ldots\}$ and set variables range over its full power set. A primitive recursive reduction is a primitive recursive map on sentence codes for which membership in the source set is equivalent to membership of the image in the target set.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Definability of natural numbers and real multiplication gives an additive reduction](definability-of-naturals-and-real-multiplication.md)
- Lemmas 11(ii), 12 and 16 of the source, as the proof of Theorem 17 uses them.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 17, in the additive normed-space part of the normed-space section, following Theorem 13.
