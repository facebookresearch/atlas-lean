# A map from a tensor product of algebras with commuting images

Let $R$ and $S$ be commutative semirings with identity, with $S$ an $R$-algebra. Let $A,B,C$ be unital $R$-algebras, not necessarily commutative. Suppose $A$ and $C$ are also $S$-algebras whose scalar actions restrict to their given $R$-actions.

Let $f:A\to C$ be an $S$-algebra homomorphism and $g:B\to C$ an $R$-algebra homomorphism. If $f(a)g(b)=g(b)f(a)$ for all $a\in A$ and $b\in B$, there is an $S$-algebra homomorphism

$$
A\otimes_R B\longrightarrow C,\qquad a\otimes b\longmapsto f(a)g(b).
$$

Here $S$ acts on the tensor product through $A$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.TensorProduct.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L152 "Algebra.TensorProduct.lift") and [`Algebra.TensorProduct.lift_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L165 "Algebra.TensorProduct.lift_tmul").
