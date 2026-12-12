# Prefix sums and heights of a normal-form equation

Let $(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n)$ be a one-variable word equation with constant words $u_i, v_i$, and fix a weighting of the alphabet, so that each word has a total and each word has the sequence of totals of its prefixes ([zero-sum words](zero-sum-words.md)). The *height* of a word is the largest of those prefix totals.

Two counting facts constrain such an equation once it has several zero-sum solutions.

1. *(Prefix sums.)* If the equation has at least two zero-sum solutions, then the sequence of totals of $u_0, \ldots, u_n$ and the sequence of totals of $v_0, \ldots, v_n$ are permutations of each other.
2. *(Common height.)* If the equation is in [normal form](one-variable-normal-form.md) and has at least three nonempty solutions, then all of its nonempty solution words have the same height, and that height is determined by the equation.

## Depends on

- [Zero-sum words and the free monoid they form](zero-sum-words.md)
- [Normal form of a one-variable word equation](one-variable-normal-form.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 5, Lemma 17 (prefix sums are permutations of each other) and Lemma 18 with Example 19 (a common height for the nonempty solutions); preprint arXiv:1805.09535v1.
