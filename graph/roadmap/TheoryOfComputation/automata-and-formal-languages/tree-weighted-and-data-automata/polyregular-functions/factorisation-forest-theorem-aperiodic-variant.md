# Factorisation forest theorem, aperiodic variant

For a homomorphism from the nonempty words to a finite aperiodic semigroup, every word has a first-order definable partition into blocks of bounded nesting height, in which three or more blocks all have the same image.

**Theorem (aperiodic variant of the Factorisation Forest Theorem).** Let $h \colon \Sigma^+ \to S$ be a semigroup homomorphism, where $S$ is a finite [aperiodic](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md) semigroup (every element $x$ has an $n$ with $x^{n+1} = x^n$, the condition that defines the aperiodic monoids, applied to the semigroup).

One can choose a partition for each nonempty word and apply the same choice recursively to its blocks. Each block is a nonempty interval of positions. A single letter is a leaf of height one. A longer word splits into at least two blocks and has height one plus the largest height of its blocks. At a split into three or more blocks, applying $h$ to their subwords gives a single common element of $S$.

A bound $M\in\mathbb N$ on the resulting height works for every word. Moreover, a single first-order predicate $\varphi(x)$ in the [ordered word model](string-to-string-mso-interpretation.md) selects precisely the left endpoints of the chosen blocks in each word.

## Depends on

- [Aperiodic finite monoids](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.2, Theorem 14, the version of the Factorisation Forest Theorem that the paper uses (for the theorem for arbitrary finite semigroups it cites I. Simon, "Factorization forests of finite height", Theoretical Computer Science 72(1), 1990, 65–94); the paper proves this variant itself, by induction on the size of $S$ and then of $\Sigma$, in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), Appendix B (Theorem 15 there).
