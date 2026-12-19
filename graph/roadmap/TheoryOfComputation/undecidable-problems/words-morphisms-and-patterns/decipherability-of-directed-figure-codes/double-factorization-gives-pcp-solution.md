# A double factorization yields a Post correspondence solution

Let $P=((x_i,y_i))_{i=1}^k$ consist of pairs of nonempty words over a finite alphabet, with $x_i\ne y_i$ for every $i$. Let $X(P)$ be its hooked-square code, with catenation without merging. If $X(P)$ fails unique decipherability, then there are indices $i_1,\ldots,i_n$, $n\geq 2$, satisfying

$$
x_{i_1}\cdots x_{i_n}=y_{i_1}\cdots y_{i_n}.
$$

The same conclusion holds if $X(P)$ fails multiset decipherability or if it fails set decipherability. The proof considers a figure of least domain size admitting two distinct tilings. Its first row encodes words, and the hooks of its leftmost column record the corresponding indices.

## Depends on

- [The hooked-square code of a Post correspondence instance](hooked-square-code-of-a-pcp-instance.md)
- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

- [When two directed hooked squares can be catenated](hooked-square-catenation.md)
- [Building the two tilings from a Post correspondence solution](pcp-solution-gives-two-factorizations.md)

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), §4.2, Lemma 2, pp. 22–24, particularly Case 6 and the identification of the two tilings with those constructed in Lemma 1.
