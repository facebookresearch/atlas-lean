# Injective algebra maps reflect integrality of an element

Let $R$ be a commutative ring with identity, and let $A$ and $B$ be associative unital $R$-algebras with central scalars. If $f:A\to B$ is an injective $R$-algebra homomorphism, then for every $x\in A$,

$$f(x)\text{ is integral over }R\quad\Longleftrightarrow\quad x\text{ is integral over }R.$$

Both tests use the same coefficient ring. Neither target algebra is assumed to be finite as an $R$-module.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [definition of integrality along a ring map](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L7441-L7453), for the monic-equation criterion along commutative ring maps. The pinned equivalence allows associative target algebras and tests the original element against its image under a given injection.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isIntegral_algHom_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L82 "isIntegral_algHom_iff").
