# Injectivity of a ring map descends after faithfully flat base change

Let $R\to T$ and $R\to S$ be unital maps of commutative rings, with $S$ faithfully flat over $R$. If the homomorphism

$$S\longrightarrow S\otimes_R T,\qquad s\longmapsto s\otimes 1_T$$

is injective, then $R\to T$ is injective. The tested map has source $S$, not $T$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.4)(4) and (9.5), p. 55, with the solution on p. 188, for reflection of exactness applied to the underlying module map with zero to its left.
- Andrew V. Sutherland, [*18.705 Commutative Algebra*, Lecture 8](https://math.mit.edu/classes/18.705/2026fa/LectureSlides8.pdf), 6 October 2026, slide 2, for the tensor test for an injective module map.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FaithfullyFlat.injective_of_tensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Descent.lean#L32 "Module.FaithfullyFlat.injective_of_tensorProduct").
