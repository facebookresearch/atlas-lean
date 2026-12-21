# The image of multivariate polynomial evaluation

Let $R$ and $A$ be commutative semirings, with $A$ an $R$-algebra. For any family $(a_i)_{i\in I}$ in $A$, the image of the $R$-algebra homomorphism

$$
R[X_i : i\in I]\longrightarrow A,\qquad X_i\longmapsto a_i,
$$

is the smallest $R$-subalgebra of $A$ containing all the $a_i$. For $I=\varnothing$ this is the image of the structure map $R\to A$.

## Sources

- Mathlib, [`MvPolynomial.aeval_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L625 "MvPolynomial.aeval_range").
