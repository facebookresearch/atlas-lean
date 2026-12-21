# Differentials of a quotient are reached by extending scalars

Let $R\to A\xrightarrow{\varphi}B$ be a tower of commutative rings with identity, with $\varphi$ surjective and $R\to B$ the composite. Then the $B$-linear map

$$
B\otimes_A\Omega_{A/R}\longrightarrow\Omega_{B/R},\qquad b\otimes d_{A/R}a\longmapsto b\,d_{B/R}(\varphi(a)),
$$

is surjective.

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.9 (Tag 00RU)](https://stacks.math.columbia.edu/tag/00RU), revision 58aa52616ac4dd2abbe09658e4f090f126371076, surjectivity at the right-hand end.
- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Proposition 2.10, p. 325.
- Pinned Mathlib: [KaehlerDifferential.mapBaseChange_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L869 "KaehlerDifferential.mapBaseChange_surjective").
