# Exactness at the middle of the conormal sequence

Let $R\to A\xrightarrow{\varphi}B$ be a tower of commutative rings with identity, with $R\to B$ the composite. Suppose $\varphi$ is surjective and put $I=\ker\varphi$. Consider

$$
I/I^2\xrightarrow{\delta} B\otimes_A\Omega_{A/R}\xrightarrow{\rho}\Omega_{B/R},
$$

where $\delta(x+I^2)=1\otimes d_{A/R}x$ and $\rho(b\otimes d_{A/R}a)=b\,d_{B/R}(\varphi(a))$. The image of $\delta$ equals the kernel of $\rho$. No injectivity assertion about $\delta$ is part of this exactness statement.

## Remarks

For the right-hand term, see [Differentials of a quotient are reached by extending scalars](quotient-differentials-surjectivity.md).

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.9 (Tag 00RU)](https://stacks.math.columbia.edu/tag/00RU), revision 58aa52616ac4dd2abbe09658e4f090f126371076, middle exactness, identifying the two tensor-factor orders.
- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Proposition 2.10, p. 325.
- Pinned Mathlib: [KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L864 "KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange").
