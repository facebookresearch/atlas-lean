# Weights and weight spaces for $\mathfrak{sl}_2$

Let $H$ be the action of $h=\operatorname{diag}(1,-1)$ on a complex $\mathfrak{sl}_2$-module $V$. The weight space with label $\lambda\in\mathbb C$ is

$$
V[\lambda]=\{v\in V:Hv=\lambda v\}.
$$

This is the [eigenspace](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) of the linear map $H$ for $\lambda$. The vectors in $V[\lambda]$ are the weight vectors of weight $\lambda$. The label $\lambda$ is a weight of $V$ precisely when $V[\lambda]\ne 0$.

## Depends on

- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](the-three-operators.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (2013), Chapter I, §8.28 and §8.29(d), p. 86 (the Cartan generator and the ordinary integer eigenspaces in finite dimension); the standing hypotheses are on p. 77.
- A. Kirillov, Jr., [*Introduction to Lie Groups and Lie Algebras*](https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf), §4.8, Definition 4.54, p. 62, for complex labels in finite-dimensional modules. For the eigenspace condition without a dimension hypothesis, see Mathlib’s [LieModule.mem_weightSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Basic.lean#L58-L66), applied to the action of the line spanned by $h$.
