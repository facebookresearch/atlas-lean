# Normed-space and Banach-space theories reduce to true universal third-order sentences

The language has a scalar sort interpreted as the ordered field $(\mathbb R,+,\cdot,<,0,1)$ and a vector sort with vector addition, zero, scalar–vector multiplication, and a real-valued norm. A theory is the set of sentences true in every member of the indicated class of real spaces. A Banach space is a normed space complete for its norm metric. Write $\mathrm{NS}$ and $\mathrm{BS}$ for the theories of arbitrary real normed spaces and Banach spaces, and $\mathrm{NS}_\infty$ and $\mathrm{BS}_\infty$ for their infinite-dimensional theories, with dimension taken over $\mathbb R$.

In standard third-order arithmetic, number variables range over $\mathbb N=\{0,1,2,\ldots\}$, type-1 variables over $\mathcal P(\mathbb N)$, and type-2 variables over $\mathcal P(\mathcal P(\mathbb N))$, with their usual membership relations. Use the source's convention: a $\Pi^2_1$ sentence has the form

$$
\forall u\;\psi(u),
$$

where $u$ is a type-2 variable and $\psi(u)$ has no type-2 quantifiers. Quantifiers over numbers and type-1 objects are permitted in $\psi$.

There is a primitive recursive reduction of each of $\mathrm{NS}$, $\mathrm{BS}$, $\mathrm{NS}_\infty$, and $\mathrm{BS}_\infty$ to the set of true $\Pi^2_1$ sentences under this full standard interpretation. A primitive recursive reduction is a primitive recursive map on sentence codes for which a sentence belongs to the indicated space theory if and only if its image is a true $\Pi^2_1$ sentence.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- The source's proof of Theorem 23.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 23 and the third-order language and $\Pi^2_1$ convention immediately preceding it, in the degree-comparison section following Corollary 22.
