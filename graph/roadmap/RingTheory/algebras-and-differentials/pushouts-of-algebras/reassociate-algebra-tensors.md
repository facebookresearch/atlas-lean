# Reassociating tensor products of algebras over two scalar rings

Let $R,S,T$ be commutative semirings with identity. Give $S$ an $R$-algebra structure and $T$ both $R$- and $S$-algebra structures. Let $A,C,D$ be unital semirings, not necessarily commutative, with $R$-algebra structures. Equip $A,C$ with $S$-algebra structures and $A$ with a $T$-algebra structure. Require compatible scalar actions in the towers $R\to S\to A$, $R\to S\to C$, $R\to T\to A$ and $S\to T\to A$.

With $T$ acting through $A$, the associator is the $T$-algebra isomorphism

$$
(A\otimes_S C)\otimes_R D\;\simeq\;A\otimes_S(C\otimes_R D),
\qquad (a\otimes c)\otimes d\longmapsto a\otimes(c\otimes d),
$$

where $a\in A$, $c\in C$ and $d\in D$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.TensorProduct.assoc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L442 "Algebra.TensorProduct.assoc").
