# The entries of a scalar tuple act separately on the tensor factor

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $I$ be a finite index set with a given enumeration of its elements and decidable equality. Denote the $S$-algebra isomorphism $A\otimes_R R^I\to A^I$ by $\theta_R$. For $x\in A$ and $r=(r_i)_{i\in I}\in R^I$,

$$\theta_R(x\otimes_R r)=(r_i\cdot x)_{i\in I}.$$

Here $r_i\cdot x$ uses the given $R$-action on $A$. Each coordinate uses its own scalar, not the sum of the entries of $r$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.piScalarRight_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L65 "Algebra.TensorProduct.piScalarRight_tmul").
