# Strong transcendence after localizing the coefficient ring

Let $R\to S\to T$ be a tower of commutative rings with compatible algebra structures, and suppose $S$ is a localization of $R$ at a multiplicative submonoid $M$ of $R$. If $x\in T$ is strongly transcendental over $R$ in $T$, then $x$ is strongly transcendental over $S$ in $T$. Here the ambient ring and element stay fixed; it is the ring of polynomial coefficients that changes.

## Sources

- M. E. Alonso, T. Coquand and H. Lombardi, [*Revisiting Zariski Main Theorem from a constructive point of view*](https://arxiv.org/pdf/1602.00597v1), *Journal of Algebra* **406** (2014), 46–68; locators in the corrected arXiv:1602.00597v1 (2016): §2.2, Lemma 2.9(2), p. 7, for inverting one base element and testing over the localized base in the localized algebra. The pinned assertion takes an arbitrary multiplicative submonoid and a compatible algebra over the resulting localization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsStronglyTranscendental.of_isLocalization_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L77 "IsStronglyTranscendental.of_isLocalization_left").
