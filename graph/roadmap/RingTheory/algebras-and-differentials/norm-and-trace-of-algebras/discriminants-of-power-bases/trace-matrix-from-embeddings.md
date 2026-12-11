# The trace matrix as a product of an embedding matrix and its transpose

Let $L/K$ be a finite separable field extension. Let $E$ be an algebraically closed field with a specified embedding $\iota:K\hookrightarrow E$. For a family $(b_i)_{i\in I}$ in $L$, set $T_{ij}=\operatorname{Tr}_{L/K}(b_i b_j)$ and $H_{i,\sigma}=\sigma(b_i)$, where $\sigma:L\hookrightarrow E$ runs through the embeddings extending $\iota$. Entrywise application of $\iota$ to $T$ gives

$$\iota(T)=HH^{\mathsf T}.$$

The product sums over the finite set of embeddings. The family itself can be infinite and need not be linearly independent. The transpose is ordinary transpose, without conjugation.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Corollary 2.20, p. 32, and the opening calculation in the proof of Proposition 2.26, p. 34. That calculation is presented for a basis; the pinned matrix identity does not require one.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.traceMatrix_eq_embeddingsMatrix_mul_trans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L437 "Algebra.traceMatrix_eq_embeddingsMatrix_mul_trans").
