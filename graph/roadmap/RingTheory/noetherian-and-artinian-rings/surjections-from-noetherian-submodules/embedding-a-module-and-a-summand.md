# A Noetherian module cannot absorb a nonzero summand by an embedding

Let $R$ be a possibly noncommutative ring with identity, $M$ a Noetherian left $R$-module, and $N$ any left $R$-module. If an $R$-linear map

$$j:M\times N\longrightarrow M$$

is injective, then any two elements of $N$ are equal; that is, $N$ is the zero module. The binary product here is the direct sum of the two modules. The map $j$ need not be surjective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsNoetherian.subsingleton_of_prod_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Orzech.lean#L66 "IsNoetherian.subsingleton_of_prod_injective").
