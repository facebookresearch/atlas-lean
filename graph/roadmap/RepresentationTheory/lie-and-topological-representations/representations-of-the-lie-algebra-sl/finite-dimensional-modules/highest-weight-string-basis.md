# The lowering string from a highest-weight vector in an irreducible module

Let $v$ be a highest-weight vector in a finite-dimensional irreducible complex $\mathfrak{sl}_2$-module $V$. Its weight is a nonnegative integer $n$. Put $w_j=F^jv$. The vectors $w_0,\ldots,w_n$ are a basis of $V$, with $w_{n+1}=0$. On this basis,

$$
H w_j=(n-2j)w_j,\qquad Fw_j=w_{j+1},\qquad E w_j=j(n-j+1)w_{j-1}\quad(0\le j\le n),
$$

with $w_{-1}=0$. Here irreducible means nonzero with no proper nonzero invariant subspace.

## Depends on

- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](the-three-operators.md)
- [Highest-weight vectors for $\mathfrak{sl}_2$](highest-weight-vector.md)
- [Weights and weight spaces for $\mathfrak{sl}_2$](weight-space.md)

## Proof depends on

- [Raising after repeated lowering on the kernel of $E$](raising-after-lowering.md)
- [Nilpotence and the weights in the kernel of the raising operator](the-kernel-of-the-raising-operator.md)
- [Jordan normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md), for independence of the nonzero string vectors: distinct eigenvalues use disjoint sets of Jordan blocks.

## Remarks

For an arbitrary distinguished triple the weight calculation is [`IsSl2Triple.HasPrimitiveVectorWith.lie_h_pow_toEnd_f`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Sl2.lean#L155 "IsSl2Triple.HasPrimitiveVectorWith.lie_h_pow_toEnd_f"). For the raising coefficient see [`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Sl2.lean#L165 "IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f"). Neither result alone asserts that the string is a basis.

## Sources

- Pavel Etingof, [*Lie groups and Lie algebras*](https://arxiv.org/pdf/2201.09397v6), arXiv:2201.09397v6, §11.4, proof of Theorem 11.16(iii), p. 64.
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §2.15, Problem 2.15.1(e–f), p. 38.
