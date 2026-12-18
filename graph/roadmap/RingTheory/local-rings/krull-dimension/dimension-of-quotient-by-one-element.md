# Dividing a Noetherian local ring by one element lowers its dimension by at most one

Let $(R, \mathfrak m)$ be a commutative Noetherian local ring and let $x \in \mathfrak m$. Then

$$
\dim R \le \dim R/xR + 1 .
$$

If moreover $x$ lies in none of the minimal prime ideals of $R$, for example if $x$ is a nonzerodivisor of $R$, then equality holds: $\dim R = \dim R/xR + 1$. Here $\dim$ is the Krull dimension.

## Depends on

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Dimension theorem for Noetherian local rings](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)
- [Every element of a minimal prime ideal is a zero divisor](minimal-prime-consists-of-zero-divisors.md)
- [Quotient of a local ring by a proper ideal is local](../local-rings-and-residue-fields/quotient-of-ne-top.md)

## Remarks

- Altman and Kleiman state a version for nonzero Noetherian semilocal modules, Corollary (21.5).
- Mathlib states the inequality, with the ideal $x R$ written as $x \cdot R$, in [ringKrullDim_le_ringKrullDim_quotSMulTop_succ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Regular.lean#L145 "ringKrullDim_le_ringKrullDim_quotSMulTop_succ"), and the equality for a nonzerodivisor $x$ in [ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Regular.lean#L174 "ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors").

## Sources

- The Stacks Project, version 58aa526 (9 December 2026), Section 10.60 (Dimension), Lemma 10.60.13, <https://stacks.math.columbia.edu/tag/00KW>.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension), Corollary (21.5).
