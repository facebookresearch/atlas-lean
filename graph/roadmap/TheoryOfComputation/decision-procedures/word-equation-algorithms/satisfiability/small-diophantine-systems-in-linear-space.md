# Checking small linear Diophantine systems in linear space

Fix a uniquely decodable code that uses the same bitstring for every occurrence of a given symbol. There is a representation and a nondeterministic feasibility test with the following bounds. For any word equation $U=V$ encoded in $m$ bits, any small linear Diophantine system $D$ relative to $U=V$ takes $O(m)$ bits to represent. The test uses $O(m)$ bits of space and has an accepting computation exactly when $D$ has a solution in nonnegative integers. Both bounds refer to the size of the equation, not the length of a written-out solution.

The representation writes constants in unary and represents a multiple of an unknown by repeated copies of it. The name of $x_X$ or $y_X$ uses the code of $X$ with a bit distinguishing the two unknowns.

## Depends on

- [Small linear Diophantine systems for a word equation](small-linear-diophantine-systems.md)
- [Nondeterministic decision in bounded space](../../../complexity-classes/time-and-space-complexity-classes/ntmdecides-in-space.md)

## Proof depends on

None.

## Expansion

Separate the initial encoding estimate, the correctness of one parity step and the space invariant of Algorithm 8.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §4, pp. 13–14, Lemma 12, Algorithm 8 and the proof of Lemma 12.
- Artur Jeż, [*Word Equations in Nondeterministic Linear Space*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol080-icalp2017/LIPIcs.ICALP.2017.95/LIPIcs.ICALP.2017.95.pdf), ICALP 2017, §2, p. 95:2 (symbol coding), p. 95:4, paragraph before Lemma 5 (application of the feasibility test).
