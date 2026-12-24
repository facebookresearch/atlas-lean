# Colons of consecutive ideal powers

Let $I$ be an ideal of a commutative Noetherian ring $R$ with identity. Use ordinary powers $I^0=R$ and $I^{k+1}=I^k I$ for $k\geq 0$. The colon at index $k$ is the ideal

$$
C_k(I)=(I^{k+1}:I^k)=\{r\in R\mid rx\in I^{k+1}\text{ for every }x\in I^k\}.
$$

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Ordinary powers by submodule multiplication](ordinary-powers-by-submodule-multiplication.md)
- [The unit ideal is the whole semiring](one-as-an-ideal.md)
- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)

## Proof depends on

None; this is a definition.

## Sources

- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules over a Noetherian ring*](https://arxiv.org/pdf/math/0608498v2), *Journal of Algebra* **311** (2007), 551–583, arXiv:math/0608498v2, §1, p. 3, the chain before Remarks 1.1, with $M=R$.
- Mathlib, [`Submodule.colon` and `Submodule.mem_colon`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L34-L44), with the ring acting on itself by multiplication.
