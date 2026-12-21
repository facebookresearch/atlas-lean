# Recovering a tensor from two coordinates with the same left factor

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $B$ and $C$ be unital associative $R$-algebras. The algebras $A,B,C$ need not have commutative multiplication. Let $\theta_{B,C}$ be the canonical comparison from $A\otimes_R(B\times C)$ to $(A\otimes_R B)\times(A\otimes_R C)$. If $a\in A$, $b\in B$ and $c\in C$, then

$$\theta_{B,C}^{-1}(a\otimes_R b,\ a\otimes_R c)=a\otimes_R(b,c).$$

Both entries on the left have the same first tensor factor. The formula does not assert that every pair of tensors can be written in this particular form.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.prodRight_symm_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L96 "Algebra.TensorProduct.prodRight_symm_tmul").
