# Localizing the ambient algebra preserves strong transcendence

Let $S$ be a commutative algebra over a commutative ring $R$, let $M$ be a multiplicative submonoid of $S$, and let $T$ be a localization of $S$ at $M$. Give $T$ the compatible $R$-algebra structure through $S$. If $x\in S$ is strongly transcendental over $R$ in $S$, then its image in $T$ is strongly transcendental over $R$ in $T$. The coefficient ring stays fixed; the localization map need not be injective.

## Sources

- M. E. Alonso, T. Coquand and H. Lombardi, [*Revisiting Zariski Main Theorem from a constructive point of view*](https://arxiv.org/pdf/1602.00597v1), *Journal of Algebra* **406** (2014), 46–68; locators in the corrected arXiv:1602.00597v1 (2016): §2.2, Lemma 2.9(1), p. 7, for localization of the ambient algebra at a multiplicative submonoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsStronglyTranscendental.of_isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L62 "IsStronglyTranscendental.of_isLocalization").
