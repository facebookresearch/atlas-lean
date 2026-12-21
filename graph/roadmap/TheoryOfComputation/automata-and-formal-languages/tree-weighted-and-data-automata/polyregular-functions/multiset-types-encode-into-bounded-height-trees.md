# Every multiset type encodes into unordered trees of bounded height

Every multiset type can be encoded into the type of unordered trees of some bounded height, by a derivable encoding that has a derivable decoding.

A [multiset type](multiset-types.md) $\Sigma$ *encodes* in a multiset type $\Gamma$ if there are [derivable functions](derivable-functions-on-multiset-types.md) $\mathsf{encode} \colon \Sigma \to \Gamma$ and $\mathsf{decode} \colon \Gamma \to \Sigma$ such that $\mathsf{encode} ; \mathsf{decode}$, which applies $\mathsf{encode}$ first, is the identity on $\Sigma$.

**Lemma (Bojańczyk and Klin).** Every multiset type encodes in $\mathsf{M}^k 1$, the type of unordered trees of height at most $k$, for some $k \in \{0, 1, \dots\}$.

## Depends on

- [Multiset types as classes of structures](multiset-types.md)
- [Derivable functions between multiset types](derivable-functions-on-multiset-types.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 4, the paragraph "Trees of bounded height" before Lemma 4.3 (encodings), and Lemma 4.3 with its proof.
