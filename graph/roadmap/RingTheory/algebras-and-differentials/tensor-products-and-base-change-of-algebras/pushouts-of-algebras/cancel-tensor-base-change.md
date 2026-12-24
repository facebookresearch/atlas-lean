# Cancelling an intermediate scalar extension in a tensor product of algebras

Let $R,S,T$ be commutative semirings with identity. Give $S$ an $R$-algebra structure and $T$ both $R$- and $S$-algebra structures. Let $A$ and $B$ be commutative semirings with identity and $R$-algebra structures. Equip $A$ also with $S$- and $T$-algebra structures, with compatible scalar actions in the towers $R\to S\to A$, $R\to T\to A$ and $S\to T\to A$.

With $T$ acting through $A$, the canonical $T$-algebra isomorphism is

$$
A\otimes_S(S\otimes_R B)\;\simeq\; A\otimes_R B,
\qquad a\otimes(s\otimes b)\longmapsto (s\cdot a)\otimes b,
$$

where $a\in A$, $s\in S$ and $b\in B$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.TensorProduct.cancelBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L469 "Algebra.TensorProduct.cancelBaseChange").
