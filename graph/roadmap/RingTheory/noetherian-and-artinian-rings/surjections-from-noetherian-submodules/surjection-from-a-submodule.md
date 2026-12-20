# A surjection from a submodule onto its Noetherian ambient module

Let $M$ be a Noetherian left module over a unital ring $R$, which need not be commutative. For any submodule $N\subseteq M$, let $f:N\to M$ be an $R$-linear map onto $M$. Then $\ker f=0$; in particular, $f$ is injective. The map assumed surjective is $f$, not the inclusion $N\hookrightarrow M$.

## Sources

- D. Ž. Djoković, [*Epimorphisms of modules which must be isomorphisms*](https://doi.org/10.4153/CMB-1973-083-0), *Canadian Mathematical Bulletin* **16** (1973), no. 4, Theorem 1(iv) and proof, pp. 513–514: the submodule assertion for a finitely generated module over a left-Noetherian ring. The proof uses stabilization in the ambient module. The pinned statement assumes directly that the module is Noetherian.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsNoetherian.injective_of_surjective_of_submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Orzech.lean#L51 "IsNoetherian.injective_of_surjective_of_submodule").
