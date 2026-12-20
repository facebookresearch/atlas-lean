# Detecting a bijective algebra map after faithfully flat base change

Let $R$ be a commutative ring and $S,T$ commutative $R$-algebras. Suppose $S$ is faithfully flat over $R$: tensoring with $S$ is exact and detects nonzero modules. If the map $S\to S\otimes_R T$ taking $s$ to $s\otimes1$ is bijective, then the structure map $R\to T$ is bijective. When $R$ is the zero ring, unitality forces both $S$ and $T$ to be zero rings, so both structure maps are bijective.

## Sources

- Mathlib, [`Module.FaithfullyFlat.bijective_of_tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Descent.lean#L50 "Module.FaithfullyFlat.bijective_of_tensorProduct").
