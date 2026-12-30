# Annihilator of an ideal

Let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $I$ be any [ideal](../../../commutative-rings/ideals-and-ideal-operations/ideal.md) of $R$. The *annihilator* of $I$ in $R$ is the ideal

$$\operatorname{Ann}_R(I)=\{r\in R:\text{ for every }x\in I,\ rx=0\}.$$

The same element $r$ must kill every element of $I$. The set contains zero, is closed under subtraction, and is closed under multiplication by elements of $R$, since $(sr)x=s(rx)$ for $s\in R$.

## Remarks

- Mathlib defines the annihilator more generally, for a submodule $N$ of a module over a semiring $R$ with identity, commutative or not: it is the ideal of all $r\in R$ with $rx=0$ for every $x\in N$ ([Submodule.annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L952 "Submodule.annihilator"), [Submodule.mem_annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L960 "Submodule.mem_annihilator")). The annihilator of $I$ is the case $N=I$, with $R$ regarded as a module over itself.
- The citation is to the arXiv preprint version.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/html/0808.3187v2), arXiv:0808.3187v2 (2011), §1, opening paragraph, definition of the annihilator of a subset, applied to an ideal.
