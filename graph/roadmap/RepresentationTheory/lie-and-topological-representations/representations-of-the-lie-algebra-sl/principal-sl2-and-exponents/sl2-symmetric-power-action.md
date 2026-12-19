# The sl₂ action on symmetric powers of the standard module

Let $U=\mathbb C^2$ with the action of $\mathfrak{sl}_2(\mathbb C)$ by matrix multiplication on columns. For an integer $n\ge 0$, write $S_n$ for $\operatorname{Sym}^n_{\mathbb C} U$ with the action induced from $U^{\otimes n}$. Let $e$ and $f$ be the upper and lower off-diagonal matrix units, respectively, and $h=\operatorname{diag}(1,-1)$. The three operators on $S_n$ act by the tensor product rule: for $X\in\{e,h,f\}$ and $u_i\in U$,

$$
X\cdot(u_1\cdots u_n)=\sum_{i=1}^n u_1\cdots u_{i-1}(Xu_i)u_{i+1}\cdots u_n.
$$

Here a product denotes the class of a pure tensor in the symmetric quotient. In degree zero the sum is empty: $S_0$ is $\mathbb C$ with zero Lie action.

## Depends on

- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](../finite-dimensional-modules/the-three-operators.md)
- [The matrix Lie action on column vectors](matrix-lie-action.md)
- [Tensor powers modulo permutation of positions](../../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/symmetric-powers/tensor-powers-modulo-permutation-of-positions.md): $\operatorname{Sym}^n$ has the index set $\{0,\ldots,n-1\}$, empty for $n=0$.

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (2013), Chapter I, §1.20(a), p. 19 (the tensor product rule, written here on symmetric products), and §§8.28–8.29, p. 86 (the generators, the natural two-dimensional module and its symmetric powers over a field of characteristic zero).
