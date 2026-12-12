# Nonerasing instances of the infinite Post correspondence problem

A morphism $h : A^* \to B^*$ of free monoids on finite alphabets is *nonerasing* if $h(a) \ne \varepsilon$ for every letter $a \in A$. A *nonerasing instance* of the [infinite Post correspondence problem](the-infinite-post-correspondence-problem.md) is a pair $(h, g)$ of nonerasing morphisms $h, g : A^* \to B^*$, given by the finite lists of the nonempty words $h(a)$ and $g(a)$ for $a \in A$.

An *infinite solution* of $(h, g)$ is an infinite word $\omega \in A^\omega$ such that $h(u)$ and $g(u)$ are comparable (one is a prefix of the other) for every finite prefix $u$ of $\omega$, as on the linked page.

**Coding.** To speak of sets of instances as sets of natural numbers, fix a standard effective coding of nonerasing instances: an injective map $c$ from the nonerasing instances (their finite lists of nonempty words, over alphabets taken to be initial segments of $\mathbb{N}$) into $\mathbb{N}$ such that $c$ is computable, the set of *valid codes*, the range of $c$, is decidable, and the decoding of a valid code back to the instance is computable. A natural number that is not a valid code is not the code of any instance. Write $\omega\mathrm{PCP}_{\mathrm{ne}} \subseteq \mathbb{N}$ for the set of valid codes of the nonerasing instances that have an infinite solution; it contains no number outside the set of valid codes.

The coding is a convention of these pages and is not taken from a source; the sources read speak only of the instances as tuples of nonempty words.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)

## Remarks

The source's claims beyond the statement above. Finkel gives the instances as tuples of nonempty words: "Notice that an instance of the ω-PCP is given by two n-tuples (x1, ..., xn) and (y1, ..., yn) of non-empty words in Γ⋆, and if there exist some solutions, these ones are infinite words over the alphabet {1, ..., n}." (Section 3), and requires of a solution that the infinite products of the words be equal: "xi1 xi2 . . . xik . . . = yi1 yi2 . . . yik . . ." (Theorem 3.2). Halava and Harju define a solution as in the statement above: "Note that h(ω) = g(ω) if the morphisms h and g agree on ω, that is, if h(u) and g(u) are comparable for all finite prefixes u of ω. We also say that such an infinite word ω is an infinite solution of the instance I = (h, g)." (Section 1). For morphisms that may erase letters the problem changes: under the prefix-comparability definition a [common erased letter gives an infinite solution](infinite-pcp-of-erasing.md).

## Sources

- Olivier Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606); read in arXiv:1107.5886v1 ([arXiv](https://arxiv.org/abs/1107.5886v1)), whose numbering is used: Section 3, Theorem 3.2 and the notice after it (instances as pairs of $n$-tuples of nonempty words, and infinite sequences of indices as solutions).
- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:[10.1051/ita:2006039](https://doi.org/10.1051/ita:2006039); read in the open-access copy at <https://www.numdam.org/item/10.1051/ita:2006039.pdf>: Section 1 (instances as pairs of morphisms, comparable words, infinite solutions).
