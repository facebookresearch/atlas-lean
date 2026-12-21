# Simple relation algebras

A *relation algebra* has a [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md) $(A,+,\cdot,-,1,0)$, an associative composition $;$ with identity $1'$ and a converse $x\mapsto x^\smile$. Here $+$ denotes join, $\cdot$ meet, $-$ complement, $1$ the greatest element and $0$ the least. An atom is a minimal nonzero element in the Boolean order $\le$. In the axioms used here, for all $x,y,z\in A$,

$$
\begin{aligned}
(x+y);z &= (x;z)+(y;z), & (x+y)^\smile &= x^\smile+y^\smile,\\
(x^\smile)^\smile &= x, & (x;y)^\smile &= y^\smile;x^\smile,\\
x^\smile;(-(x;y)) &\le -y.
\end{aligned}
$$

A homomorphism preserves joins, meets, $0$, $1$, composition, $1'$ and converse. A relation algebra is *simple* exactly when it has at least two elements and every homomorphism from it to a relation algebra is injective or has a one-element image. The target carriers range over the same universe of sets as $A$.

## Remarks

The source's claims beyond the statement above. Hirsch, Hodkinson and Kurucz (§3, pp. 4–5 of the preprint) (not read; unverified) use associativity, the two identity laws, involutivity of converse, distribution of composition in both arguments and of converse over joins, and the [cycle law](relation-algebra-cycle-law.md) on a Boolean algebra. They call an algebra atomic if its Boolean reduct is atomic, note that finite algebras are atomic and recall the simplicity criterion $1;x;1=1$ for every $x\ne 0$. Here the one-element algebra is excluded from the simple algebras.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, *On modal logics between K × K × K and S5 × S5 × S5*, Journal of Symbolic Logic 67(1), 2002, pp. 221–234, [authors’ preprint of 12 September 2000](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), §3, pp. 4–5 (not read; unverified).
- CSLib, revision `22b39634cb3dc80d829683ad1f65c5680b722309`, `Cslib/Foundations/RelationAlgebra/`, `Basic.lean` (`Cslib.RelationAlgebra`) and `Hom.lean` (`Cslib.RelationAlgebraHom`).
