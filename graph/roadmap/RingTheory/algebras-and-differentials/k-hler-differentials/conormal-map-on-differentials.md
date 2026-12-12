# The conormal map sends a relation to its differential

Given unital maps of commutative rings $R\to A\xrightarrow{\varphi}B$, let $I=\ker\varphi$. There is an $A$-linear map

$$
I/I^2\longrightarrow B\otimes_A\Omega_{A/R},\qquad x+I^2\longmapsto 1\otimes d_{A/R}x \quad(x\in I).
$$

The $A$-action on the target comes from $\varphi$. Defining this map does not require $\varphi$ to be surjective.

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.9 (Tag 00RU)](https://stacks.math.columbia.edu/tag/00RU), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for the conormal map of a surjection, with the tensor factors in the opposite order. The source assumes surjectivity; the pinned construction of the map itself does not.
- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Proposition 2.10, p. 325, for a quotient by an ideal.
- Pinned Mathlib: [KaehlerDifferential.kerCotangentToTensor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L801 "KaehlerDifferential.kerCotangentToTensor").
