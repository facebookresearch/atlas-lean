# A relative derivation with values in a semimodule

Let $R$ be a commutative semiring with identity and $A$ a commutative unital $R$-algebra. Let $M$ be an additive commutative monoid with semimodule structures over $R$ and $A$. An **$R$-derivation** from $A$ to $M$ is an $R$-linear map $D:A\to M$ with $D(1)=0$ and

$$ D(ab)=a\cdot D(b)+b\cdot D(a)\qquad(a,b\in A). $$

The equation at $1$ is part of the definition; additive cancellation in $M$ is not assumed.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.131.1 (Tag 00RN)](https://stacks.math.columbia.edu/tag/00RN), for the ring-and-module definition. The pinned semiring definition explicitly requires vanishing at the identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Derivation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L47 "Derivation").
