# Derivations vanish on scalars

Let $R$ and $A$ be commutative semirings with identity, with $A$ an $R$-algebra via $\eta\colon R\to A$.
Let $M$ be an additive commutative monoid with semimodule structures over $R$ and over $A$.
Suppose that $D\colon A\to M$ is an $R$-derivation: it is $R$-linear, $D(1)=0$, and
$D(ab)=a\cdot D(b)+b\cdot D(a)$ for all $a,b\in A$. Then for every $r\in R$,

$$
D(\eta(r))=0.
$$

The structure map $\eta$ need not be injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Derivation.map_algebraMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L133-L134 "Derivation.map_algebraMap").
