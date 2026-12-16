# Recovering a pure ideal from prime localization maps

Suppose $I$ is a pure ideal of a commutative ring $R$ with identity. Form the product of the local rings $R_P$ over all prime ideals $P$ containing $I$. The ring map into this product has the ordinary localization map as its $P$-coordinate. Its kernel is precisely $I$:

$$
\ker\!\left(R\longrightarrow\prod_{P\supseteq I,\; P\text{ prime}}R_P\right)=I.
$$

The indexing condition is containment of $I$; the product is not restricted to maximal or minimal primes.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 04PT](https://stacks.math.columbia.edu/tag/04PT), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof of Lemma 10.108.3, the kernel formula for recovering the ideal.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ker_piRingHom_atPrime_eq_of_pure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L112 "Ideal.ker_piRingHom_atPrime_eq_of_pure").
