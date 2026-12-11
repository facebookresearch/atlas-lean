# A surjective ring map induces a surjection on conormal modules of image ideals

Let $\pi:A\to B$ be a surjective homomorphism of commutative rings with identity, and let $K=\ker\pi$. Take ideals $J\subseteq A$ and $I\subseteq B$ such that $\pi^{-1}(I)=K+J$. Give $I/I^2$ its $A$-module structure through $\pi$.

The induced $A$-linear map

$$J/J^2\longrightarrow I/I^2,\qquad x+J^2\longmapsto \pi(x)+I^2,$$

is surjective: every class in $I/I^2$ has a representative of the form $\pi(x)$ with $x\in J$. The sum $K+J$ in the hypothesis does not require $K\subseteq J$.

## Sources

- Benjamin Briggs, [*Vasconcelos’ Conjecture on the Conormal Module*](https://spiral.imperial.ac.uk/server/api/core/bitstreams/dc28a53f-67e9-4772-8b80-43a14ab6b8a2/content), Imperial repository PDF of 16 August 2024, p. 1, opening paragraph of the introduction, for the conormal module over the quotient of a commutative Noetherian ring. The surjection here requires no Noetherian hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the surjectivity statement: [Ideal.mapCotangent_surjective_of_comap_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L408 "Ideal.mapCotangent_surjective_of_comap_eq").
