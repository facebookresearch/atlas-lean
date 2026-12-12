# Factorisation forest theorem, aperiodic variant

For a homomorphism from the nonempty words to a finite aperiodic semigroup, every word has a first-order definable partition into blocks of bounded nesting height, in which three or more blocks all have the same image.

**Theorem (aperiodic variant of the Factorisation Forest Theorem).** Let $h \colon \Sigma^+ \to S$ be a semigroup homomorphism, where $S$ is a finite [aperiodic](../syntactic-monoids/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md) semigroup (every element $x$ has an $n$ with $x^{n+1} = x^n$, the condition that defines the aperiodic monoids, applied to the semigroup). Then there is a function that assigns to each string in $\Sigma^+$ a partition of its positions into intervals, called *blocks*, such that:

1. All blocks are nonempty, and every string of length at least $2$ has at least two blocks.
2. If a string has at least three blocks, then all of its blocks have the same value under $h$.
3. There is $M \in \mathbb{N}$ such that all strings have height at most $M$, where letters have height $1$ and any other string has height one more than the maximum of the heights of its blocks.
4. There is a first-order formula $\varphi(x)$ over the [ordered model](string-to-string-mso-interpretation.md) such that, for every string $w$, the positions satisfying $\varphi$ are exactly the first positions of the blocks of $w$.

## Depends on

- [Aperiodic finite monoids](../syntactic-monoids/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.2, Theorem 14, the version of the Factorisation Forest Theorem that the paper uses (for the theorem for arbitrary finite semigroups it cites I. Simon, "Factorization forests of finite height", Theoretical Computer Science 72(1), 1990, 65–94); the paper proves this variant itself, by induction on the size of $S$ and then of $\Sigma$, in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), Appendix B (Theorem 15 there).
