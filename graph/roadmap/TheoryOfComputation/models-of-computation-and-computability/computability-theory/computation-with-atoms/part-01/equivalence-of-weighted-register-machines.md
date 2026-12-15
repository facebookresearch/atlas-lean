# Deciding equivalence of weighted orbit-finite automata

Equivalence of two equivariant weighted orbit-finite automata over equality atoms or ordered rational atoms is decidable. In particular, one can compare their outputs on every finite word without enumerating all words or all atom valuations.

Take the same input alphabet, with rational weights given effectively, and use the finite representations of Section 3. The question is equality of field values on every input word, not equality of accepting paths. The source gives deterministic time $2^{\mathrm{poly}(k)}n^{O(k)}$ in its orbit parameters, where $n$ counts state orbits in the disjoint union and $k$ is its atom dimension. The bound is polynomial in the orbit count for fixed $k$; it is not a bit-cost guarantee independent of the representation of an arbitrarily long rational coefficient.

A short distinguishing word uses a bounded supply of atoms. By symmetry one can choose representatives from a fixed finite supply; the non-guessing restrictions keep the effective finite restrictions closed under nonzero runs. Finite weighted-automaton equivalence then tests the restricted systems. This is not an equivalence algorithm for all nondeterministic, unweighted register automata.

## Depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)
- [Short distinguishing words for weighted orbit-finite automata](short-distinguishing-words-for-atom-automata.md)
- [Equivalence of weighted automata over a field is decidable](../../../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/equivalence-of-weighted-automata-over-a-field.md)

## Expansion

Detail the finite restriction to supported states and letters, and the size and effectivity bounds for that restriction in Lemma 5.2. State the representation and field-arithmetic convention when expanding the complexity estimate.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, Theorem 3.5 and Example 3.4; §5, Lemmas 5.1 and 5.2 in the journal edition.
