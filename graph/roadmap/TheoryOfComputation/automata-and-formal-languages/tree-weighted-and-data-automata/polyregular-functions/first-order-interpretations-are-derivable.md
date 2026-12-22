# First-order interpretations between multiset types are exactly the derivable functions

On multiset types, the functions given by first-order interpretations are exactly those derivable from prime functions by combinators, and each description can be computed from the other; these functions are the polyregular functions between multiset types.

**Theorem (Bojańczyk and Klin).** Let $f \colon \Sigma \to \Gamma$ be a function between [multiset types](multiset-types.md), each viewed as a class of structures. Then $f$ is a [first-order interpretation](first-order-interpretation-with-components.md) if and only if it is [derivable](derivable-functions-on-multiset-types.md). The translation is effective in both directions: from a first-order interpretation one can compute a derivation of the same function, and from a derivation a first-order interpretation.

The functions between multiset types described in these two equivalent ways are the *polyregular functions* between multiset types.

## Remarks

The source's claims beyond the statement above. Quoted from Bojańczyk and Klin, arXiv:2311.04180v1, CC BY 4.0: Section 1, item (1): "One example of such a polyregular function is the product operation $(\mathsf{M}\Sigma) \times (\mathsf{M}\Gamma) \to \mathsf{M}(\Sigma \times \Gamma)$, that inputs two multisets, of cardinalities $n$ and $m$, respectively, and outputs a single multiset of cardinality $n \cdot m$. This function has quadratic output size." Section 3, after Example 3: "By Lemma 4.3 below, all multiset types can be viewed as a special case of trees of bounded height. For such structures first-order logic has the same expressive power as monadic second-order logic, see [Elberfeld et al. 2016, Theorem 1.1]."

## Depends on

- [Multiset types as classes of structures](multiset-types.md)
- [First-order interpretation with components](first-order-interpretation-with-components.md)
- [Derivable functions between multiset types](derivable-functions-on-multiset-types.md)

## Proof depends on

- [Every multiset type encodes into unordered trees of bounded height](multiset-types-encode-into-bounded-height-trees.md)

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 1, item (1) (polyregular functions on multiset types by two equivalent models; the product example); Section 2, last paragraph (the two definitions of the class); Section 3, the paragraph after Example 3; Section 4, Theorem 4.4 and its proof in Section 4.1, which uses Lemma 4.3; Section 6, the paragraph after Theorem 6.1 (the proof of Theorem 4.4 is effective in both directions).
