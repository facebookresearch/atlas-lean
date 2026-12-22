# Equivalence of polyregular functions between multiset types is decidable

Two polyregular functions on nested multisets may describe the same output in different orders; whether two given ones produce isomorphic outputs on every input is decidable.

The *polyregular functions* between [multiset types](multiset-types.md) are the functions between them that are [first-order interpretations](first-order-interpretation-with-components.md), equivalently the [derivable functions](derivable-functions-on-multiset-types.md). Nested multisets are unordered trees of bounded height, which can have nontrivial isomorphisms, so the outputs are compared up to isomorphism.

**Theorem (Bojańczyk and Klin).** There is an algorithm that, given multiset types $\Sigma$ and $\Gamma$ and two polyregular functions $f, g \colon \Sigma \to \Gamma$, each given as a first-order interpretation or as a derivation, decides whether $f(x)$ and $g(x)$ are isomorphic for every input $x \in \Sigma$.

## Remarks

The source's claims beyond the statement above. Quoted from Bojańczyk and Klin, arXiv:2311.04180v1, CC BY 4.0: Section 6, after Theorem 6.1: "We will prove Theorem 6.1 by reducing it to the equivalence problem for quantifier-free tree-to-tree interpretations that was shown decidable in Theorem 5.1. The reduction is non-elementary, i.e. both its running time and the size of the output instance are towers of exponentials whose height is polynomial in the input size." Section 1, item (2): "Our algorithm uses two main ingredients: a quantifier-elimination result, and an algorithm for the quantifier-free case that uses a data structure that involves trees with edge weights taken from a polynomial ring $\mathbb{Z}[X]$." Abstract: "In all cases studied in this paper, first-order logic and mso have the same expressive power, and hence all results apply also to mso interpretations."

## Depends on

- [Multiset types as classes of structures](multiset-types.md)
- [First-order interpretation with components](first-order-interpretation-with-components.md)
- [Derivable functions between multiset types](derivable-functions-on-multiset-types.md)

## Proof depends on

- [First-order interpretations between multiset types are exactly the derivable functions](first-order-interpretations-are-derivable.md)
- [Every multiset type encodes into unordered trees of bounded height](multiset-types-encode-into-bounded-height-trees.md)
- [Quantifier elimination for multiset types by a non-copying surjection](quantifier-elimination-for-multiset-types.md)
- [Equivalence of quantifier-free interpretations between trees of bounded height is decidable](quantifier-free-tree-interpretation-equivalence.md)

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: abstract; Section 1, items (1) and (2) and the paragraph "Context" (polyregular functions on multiset types; equivalence as isomorphism of outputs, nontrivial for unordered trees; the two ingredients of the algorithm); Section 6, Theorem 6.1 and the two paragraphs after it (inputs as interpretations or derivations; the non-elementary reduction); Section 6.2 (the reduction, through Theorem 4.4, Lemma 4.3, Lemma 6.2, Lemma 6.3 and Theorem 5.1).
