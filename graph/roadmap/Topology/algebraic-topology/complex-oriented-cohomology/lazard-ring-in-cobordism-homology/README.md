# Lazard ring in cobordism homology

The map from the Lazard ring $L$ classifying the formal group law of the canonical complex orientation of $MU$, followed by the integral Hurewicz map, embeds $L$ in $H_*(MU;\mathbb Z)$. In the standard homology generators $b_i$ of degree $2i$, this composite classifies the additive law in the coordinate $g(T)=T+\sum_{i\geq 1}b_iT^{i+1}$. It becomes an isomorphism over $\mathbb Q$.

## Idea

There are two natural coordinates on the same line bundles: one from ordinary cohomology and one from complex cobordism. The series $g$ compares them. To see the integral information that rationalization loses, look in each degree modulo products of positive-degree elements. In degree $2n$ for $n\geq 1$, the image has index $p$ if $n+1$ is a positive power of a prime $p$, and index one otherwise.

## Statements

- [Hurewicz embedding of the Lazard ring](hurewicz-embedding.md)
- [Lazard indecomposables in additive coordinates](lazard-indecomposables.md)
- [Lifting generators of the Lazard indecomposables](lifting-lazard-generators.md)

## In Mathlib

- [Gcd of the interior binomial coefficients in a prime-power row](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Lucas.lean#L203 "Choose.gcd_choose_eq_minFac_of_isPrimePow")
- [Gcd of the interior binomial coefficients in a non-prime-power row of index greater than one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Lucas.lean#L216 "Choose.gcd_choose_eq_one_of_not_isPrimePow")

## Sources

- Jacob Lurie, [*Chromatic Homotopy Theory*](https://people.math.harvard.edu/~lurie/252x.html), Harvard Math 252x, 2010, Lecture 2, Lemma 6 and Lemmas 8–10; Lecture 7, Claim 4 and Corollaries 6–7; Lecture 10, proof of Theorem 4.
