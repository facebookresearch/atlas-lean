# Decipherability of directed figure codes

For directed figures, two factorizations can give the same labeled subset of the grid with the same start and end points. Unique, multiset, set and numerical decipherability ask what these factorizations must share: their ordered factors, their multiplicities, their sets of factors or just their lengths.

- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Four undecidable problems

For two-sided codes with catenation without merging, each of these four decision problems is undecidable. The one-sided case and the two-sided case with parallel translation vectors are decidable for all four. With an associative merging function the distinction is different: a two-sided code cannot be uniquely, multiset or numerically decipherable as an $m$-code. Moczurad's 2017 classification leaves set decipherability for two-sided $m$-codes open.

- [Unique decipherability is undecidable for two-sided directed figure codes](unique-decipherability-is-undecidable.md)
- [Multiset decipherability is undecidable for two-sided directed figure codes](multiset-decipherability-is-undecidable.md)
- [Set decipherability is undecidable for two-sided directed figure codes](set-decipherability-is-undecidable.md)
- [Numerical decipherability is undecidable for two-sided directed figure codes](numerical-decipherability-is-undecidable.md)

## The reduction from the Post correspondence problem

The reduction uses hook heights to encode letters and indices in a one-letter figure alphabet. Its two tilings distinguish ordered factors, multisets and sets, but have the same number of factors. Numerical decipherability therefore uses a different construction.

- [The Post correspondence input for the hooked-square reduction](pcp-input-for-hooked-squares.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [When two directed hooked squares can be catenated](hooked-square-catenation.md)
- [The hooked-square code of a Post correspondence instance](hooked-square-code-of-a-pcp-instance.md)
- [The hooked-square code is two-sided](hooked-square-code-is-two-sided.md)
- [A Post correspondence solution gives two factorizations](pcp-solution-gives-two-factorizations.md)
- [A double factorization yields a Post correspondence solution](double-factorization-gives-pcp-solution.md)
- [The 25-square replacement for numerical decipherability](numerical-decipherability-replacement.md)

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), Definitions 4–9, Theorems 1–4, §4.2 (the reduction) and §4.3 (the classification).
