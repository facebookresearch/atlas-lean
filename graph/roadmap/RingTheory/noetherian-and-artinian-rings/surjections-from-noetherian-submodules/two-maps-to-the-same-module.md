# An embedding into a Noetherian module forces every surjection onto it to be injective

Let $R$ be a ring with identity, not necessarily commutative. Let $M$ and $N$ be left $R$-modules and assume $M$ is Noetherian: ascending chains of its submodules stabilize. Given two $R$-linear maps

$$i,f:N\longrightarrow M,$$

if $i$ is injective and $f$ is surjective, then $f$ is injective. No compatibility between $i$ and $f$ is assumed. The chain condition is imposed on the target $M$, not on the ring.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsNoetherian.injective_of_surjective_of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Orzech.lean#L40 "IsNoetherian.injective_of_surjective_of_injective").
