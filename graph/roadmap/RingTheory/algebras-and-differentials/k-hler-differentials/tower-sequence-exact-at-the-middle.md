# Exactness at the middle of the tower sequence for differentials

Let $R\to A\xrightarrow{\varphi}B$ be unital maps of commutative rings, using their composite for $R\to B$. Consider the $B$-linear maps

$$
B\otimes_A\Omega_{A/R}\xrightarrow{\alpha}\Omega_{B/R}\xrightarrow{\beta}\Omega_{B/A}.
$$

Here $\alpha(b\otimes da)=b\,d_{B/R}(\varphi(a))$, and $\beta$ sends $d_{B/R}b$ to $d_{B/A}b$. The elements killed by $\beta$ are precisely the elements in the image of $\alpha$.

## Remarks

For the last arrow of the sequence, see [Passing to a larger base in a tower surjects on differentials](tower-sequence-surjectivity.md).

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.131.7 (Tag 00RS)](https://stacks.math.columbia.edu/tag/00RS), revision 58aa52616ac4dd2abbe09658e4f090f126371076, exactness at the middle term.
- The CRing Project, [*The CRing Project*](https://math.uchicago.edu/~amathew/CRing.pdf), PDF of 8 October 2011, Chapter 12, Proposition 2.9, p. 324, for the first exact sequence.
- Pinned Mathlib: [KaehlerDifferential.exact_mapBaseChange_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L781 "KaehlerDifferential.exact_mapBaseChange_map").
