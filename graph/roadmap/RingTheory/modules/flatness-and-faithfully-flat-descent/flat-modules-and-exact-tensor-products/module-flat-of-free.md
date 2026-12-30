# Free semimodules are flat

Let $R$ be a commutative semiring and $M$ a free $R$-semimodule, with no restriction on the size of its basis. Then $M$ is flat: for every injective linear map $f:N\to P$ of $R$-semimodules, the map

$$
f\otimes\mathrm{id}_M:N\otimes_R M\longrightarrow P\otimes_R M
$$

is injective.

## Sources

- Mathlib, [`Module.Flat.of_free`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Basic.lean#L232) and [flatness in terms of injective linear maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Basic.lean#L107-L144).
