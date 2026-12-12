# An injective endomorphism of an Artinian semimodule is surjective

Let $R$ be a unital semiring, not necessarily commutative, and $M$ a left $R$-semimodule. Suppose $M$ is Artinian: every decreasing sequence of $R$-subsemimodules eventually stays constant.

If $f:M\to M$ is $R$-linear and injective, then for every $y\in M$ there exists $x\in M$ such that $f(x)=y$. This concerns a map from the semimodule to itself; no finite generation, ascending chain condition or additive inverses are required.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (16.26), p. 100, for the Artinian chain condition in the commutative-ring module setting. The injective-to-surjective implication for a semimodule endomorphism is credited to the pinned result, not to that definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinian.surjective_of_injective_endomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L153 "IsArtinian.surjective_of_injective_endomorphism").
