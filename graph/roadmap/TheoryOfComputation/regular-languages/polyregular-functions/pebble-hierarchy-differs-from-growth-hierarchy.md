# Pebble transducers need unboundedly many pebbles for quadratic growth

Unlike the logical dimension, the number of pebbles a pebble transducer needs is not determined by the growth rate of the function it computes: already for quadratic output there is no bound on the number of pebbles required.

A *$k$-pebble transducer* is a two-way transducer that can mark up to $k$ input positions with pebbles kept on a stack: only the most recently placed pebble can be moved, and the head counts as a pebble, so two-way transducers are $1$-pebble transducers and a $k$-pebble transducer has output size $O(n^k)$. Equivalently, it is a [string-to-string MSO interpretation with components](mso-word-interpretations-with-components.md) whose consecutive configurations (state together with the tuple of pebble positions) obey stack discipline: one tuple is a prefix of the other, or both have the same length and differ only in the last position. This model computes the same functions as the classical operational definition of pebble transducers, for every number of pebbles.

**Theorem (Bojańczyk).** For every $k$ there is a polyregular function with quadratic growth rate that is not computed by any $k$-pebble transducer.

Since quadratic growth is the same as being an MSO interpretation of dimension $2$, imposing stack discipline on an interpretation can increase its dimension arbitrarily. For $k = 1$ there is no gap: stack discipline is vacuous in dimension one, and one-pebble transducers compute exactly the functions of dimension-one MSO interpretations, the regular functions.

This result corrects an earlier published claim (Lhote, LICS 2020, Theorem 10) that a polyregular function with output $O(n^k)$ is computed by a $k$-pebble transducer. The correct level-by-level statement holds for dimension, not for pebbles. Papers that do not count the head as a pebble shift the indices by one.

## Depends on

- [String-to-string MSO interpretation with components](mso-word-interpretations-with-components.md)
- [Growth rate of a polyregular function equals its MSO interpretation dimension](growth-rate-equals-mso-interpretation-dimension.md)

## Proof depends on

- [String-to-string MSO interpretation with components](mso-word-interpretations-with-components.md)
- [Growth rate of a polyregular function equals its MSO interpretation dimension](growth-rate-equals-mso-interpretation-dimension.md)

## Expansion

The proof (Section 3 of the source, including the deatomization theorem, Theorem 3.10, and the lifting argument) is long and should be split into pages: the pebble-transducer definition and Lemma 3.2 first, then the lower-bound construction.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 1 (the three hierarchies, the pebble counting convention in footnote 1, and the statement that the result corrects Lhote's Theorem 10), Section 3, Definition 3.1 (pebble transducers as stack-disciplined MSO interpretations), Lemma 3.2 (equivalence with the classical model) and Theorem 3.3 (quadratic functions needing more than $k$ pebbles), with the remark after it on the case $k = 1$.
- N. Lhote, "Pebble minimization of polyregular functions", LICS 2020, 703–712, [doi:10.1145/3373718.3394804](https://doi.org/10.1145/3373718.3394804); read in [arXiv:2006.16645v1](https://arxiv.org/abs/2006.16645v1), whose numbering is cited here: Section 2, Theorem 10 (the claim that growth $O(n^k)$ implies realizability with $k$ pebbles), cited here only as the statement shown false.
