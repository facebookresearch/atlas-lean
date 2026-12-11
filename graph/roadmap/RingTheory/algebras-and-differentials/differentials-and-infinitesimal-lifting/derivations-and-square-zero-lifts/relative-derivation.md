# A relative derivation with values in a semimodule

Let $R$ be a commutative semiring with identity and $A$ a commutative unital $R$-algebra. Let $M$ be an additive commutative monoid with semimodule structures over $R$ and $A$. An **$R$-derivation** from $A$ to $M$ is an $R$-linear map $D:A\to M$ with $D(1)=0$ and

$$ D(ab)=a\cdot D(b)+b\cdot D(a)\qquad(a,b\in A). $$

The equation at $1$ is part of the definition; additive cancellation in $M$ is not assumed.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [definition of relative derivations and change of target](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L33794-L33820), for derivations into modules over commutative rings. The pinned definition permits semirings and states the condition on the identity explicitly.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Derivation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L47 "Derivation").
