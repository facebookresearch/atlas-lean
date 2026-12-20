# Building the two tilings from a Post correspondence solution

The forward direction of Moczurad's reduction starts with a Post correspondence solution. Its proof obligation is to construct the two factorizations using the basic and annex figures of the hooked-square code, with catenation **without** merging.

## Expansion

Let $P=((x_i,y_i))_{i=1}^k$ consist of pairs of nonempty words over a finite alphabet, with $x_i\ne y_i$ for each $i$. Given indices $i_1,\ldots,i_n$, $n\geq2$, for which $x_{i_1}\cdots x_{i_n}=y_{i_1}\cdots y_{i_n}$, specify the $x$- and $y$-side sequences of factors. Check that the translated domains on each side are disjoint, including where the end basic figure meets the annex row. The required witness is equality of the resulting directed figures up to translation, with different sets of factors in the two sequences.

## Depends on

- [The hooked-square code of a Post correspondence instance](hooked-square-code-of-a-pcp-instance.md)
- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

- [When two directed hooked squares can be catenated](hooked-square-catenation.md)

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), §4.2: Figures 8–9, pp. 19–20 (the pieces); Lemma 1 and Example 7, Figures 10–11, pp. 21–23 (the forward tilings); discussion after Lemma 2, p. 24 (the three decipherability notions).
