# The product of two circulant matrices is circulant

Let $I$ be a finite additive group, not necessarily commutative, with $i-j=i+(-j)$. Let $A$ be a semiring whose multiplication need not be associative or commutative, and need not have an identity. For $v\colon I\to A$ let $\operatorname{circ}(v)$ be its [circulant matrix](circulant-matrix-of-a-function.md), with entries $v(i-j)$. Then, for all $v,w\colon I\to A$,

$$
\operatorname{circ}(v)\operatorname{circ}(w)=\operatorname{circ}(v*w),\qquad (v*w)(i)=\sum_{l\in I}v(i-l)\,w(l).
$$

The function $v*w$ is also the product of the matrix $\operatorname{circ}(v)$ and the column $w$.

## Sources

- Pinned Mathlib: [Matrix.circulant_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Circulant.lean#L115 "Matrix.circulant_mul").
