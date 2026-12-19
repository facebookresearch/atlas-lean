# A pure ideal equals its square

Suppose $I$ is an ideal of a commutative ring $R$ with identity and $R/I$ is flat over $R$. Multiplying $I$ by itself gives back the same ideal:

$$
I\,I=I.
$$

Here idempotence refers to the ideal under ideal multiplication, not to each of its elements under ring multiplication.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 04PS](https://stacks.math.columbia.edu/tag/04PS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.108.2(1)–(2), for intersections with arbitrary ideals.
- The Stacks Project, *Commutative Algebra*, [Tag 05KK](https://stacks.math.columbia.edu/tag/05KK), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof of Lemma 10.108.5, first implication, where the square equality is used for a finitely generated pure ideal; the credited result has no finite-generation hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.isIdempotentElem_of_pure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L68 "Ideal.isIdempotentElem_of_pure").
