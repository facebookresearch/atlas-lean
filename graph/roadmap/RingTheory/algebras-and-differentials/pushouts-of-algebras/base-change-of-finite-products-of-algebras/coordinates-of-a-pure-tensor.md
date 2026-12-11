# A pure tensor under the finite-product isomorphism

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $I$ be a finite index set with a given enumeration of its elements and decidable equality. For each $i\in I$, let $B_i$ be a unital associative $R$-algebra. Scalar multiplication by $S$ on each tensor product is through $A$. Write $\theta_I$ for the canonical $S$-algebra isomorphism from $A\otimes_R(\prod_i B_i)$ to $\prod_i(A\otimes_R B_i)$. For every $x\in A$ and every tuple $b=(b_i)_{i\in I}$ one has

$$\theta_I(x\otimes_R b)=(x\otimes_R b_i)_{i\in I}.$$

The left factor $x$ is unchanged in every coordinate; it is the right tensor factor that is projected.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, “Review of tensor products”, p. 21, for the action on elementary tensors of tensoring two module homomorphisms. The map on the page is an algebra isomorphism.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.piRight_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L56 "Algebra.TensorProduct.piRight_tmul").
