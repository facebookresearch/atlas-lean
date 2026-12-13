# Decidable theories of one-dimensional normed spaces and of inner product and Hilbert spaces

The normed-space language has a scalar sort interpreted as the ordered field $(\mathbb R,+,\cdot,<,0,1)$ and a vector sort with vector addition, zero, scalar–vector multiplication, and a real-valued norm; the inner-product language has the same symbols with an inner product in place of the norm. A theory is the set of sentences true in every member of the indicated class of real spaces.

1. The theory $\mathrm{NS}_1$ of $1$-dimensional real normed spaces is decidable.
2. Write $\mathrm{IP}$, $\mathrm{IP}_{\mathrm F}$ and $\mathrm{IP}_\infty$ for the theories of real inner product spaces whose dimension is unconstrained, finite, and infinite, and $\mathrm{HS}$, $\mathrm{HS}_{\mathrm F}$ and $\mathrm{HS}_\infty$ for the theories of real Hilbert spaces with the same constraints on the dimension. These six theories are all decidable. Moreover $\mathrm{IP}=\mathrm{IP}_{\mathrm F}=\mathrm{HS}=\mathrm{HS}_{\mathrm F}$ and $\mathrm{IP}_\infty=\mathrm{HS}_\infty$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- For part 1, the reduction of $\mathrm{NS}_1$ to the theory of the real numbers, since every $1$-dimensional real normed space is isomorphic to $\mathbb R$ with absolute value as the norm (source, opening of §5), together with the decidability of the theory of the real field: [Quantifier elimination preserves truth](../../../model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md).
- For part 2, the source's proof of Theorem 36, §6.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: the opening paragraph of §5 (for $\mathrm{NS}_1$) and Theorem 36, §6.
