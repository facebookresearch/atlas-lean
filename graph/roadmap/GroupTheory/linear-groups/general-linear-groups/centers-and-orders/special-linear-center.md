# Center of the special linear group

Let $F$ be a field and $n\ge 2$. A matrix is central in $\mathrm{SL}_n(F)$ if and only if it has the form $\lambda I_n$, where $I_n$ is the identity matrix and $\lambda\in F$ satisfies $\lambda^n=1$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Center of a group](../../../group-basics/group-center.md)

## Proof depends on

- [Elementary transvection](../../double-commutators-of-transvections/is-elementary-transvection.md)

## Remarks

[`Matrix.SpecialLinearGroup.mem_center_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff") gives the corresponding characterization over an arbitrary commutative ring.

## Sources

- Keith Conrad, [*Simplicity of $\mathrm{PSL}_n(F)$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf), November 2024, §3, proof of Theorem 3.2, p. 4 (degree two), and §4, proof of Theorem 4.1, p. 5 (higher degree); in higher degree the kernel of the action on $\mathbb{P}^{n-1}(F)$ is computed there, and its identification with the center is left to the reader.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, p. 59, for the determinant condition on scalar matrices.
