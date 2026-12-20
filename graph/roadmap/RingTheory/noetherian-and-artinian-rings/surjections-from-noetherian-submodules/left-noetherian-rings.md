# The Orzech property of a left-Noetherian ring

Let $R$ be a ring with identity whose left ideals satisfy the ascending chain condition. Then $R$ has the **Orzech property**: for every finitely generated unital left $R$-module $M$, every submodule $N\subseteq M$, and every surjective $R$-linear map $f:N\to M$, the map $f$ is injective. No hypothesis on the right ideals of $R$ is required.

## Sources

- D. Ž. Djoković, [*Epimorphisms of modules which must be isomorphisms*](https://doi.org/10.4153/CMB-1973-083-0), *Canadian Mathematical Bulletin* **16** (1973), no. 4, Definitions 1–2, Theorem 1(ii),(iv), p. 513, and the proof continuing on p. 514, for the property on finitely generated left modules and its left-Noetherian case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsNoetherianRing.orzechProperty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Orzech.lean#L83 "IsNoetherianRing.orzechProperty").
