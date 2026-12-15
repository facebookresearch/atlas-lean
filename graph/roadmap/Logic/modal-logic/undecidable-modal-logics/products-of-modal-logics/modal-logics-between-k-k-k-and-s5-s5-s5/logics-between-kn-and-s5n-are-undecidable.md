# Every set of n-modal formulas between Kⁿ and S5ⁿ is undecidable for n ≥ 3

Let $n \ge 3$ and let $L$ be a set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then $L$ is undecidable.

Here $n$-modal formulas and the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "Let $n \ge 3$ and let $L$ be any set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then the following hold. Theorem 1. $L$ is undecidable." (p. 2), and: "Now Theorems 1 and 2 follow straightforwardly from (∗) and Lemmas 5, 6." (p. 3). It also states: "Formulas of this language, using propositional variables from some fixed countably infinite set, are called $n$-modal formulas." (p. 1).

Kurucz states, as Theorem 42, that for $n \ge 3$ every $n$-modal logic $L$ (in the chapter, a normal modal logic) with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$ is undecidable and lacks the product finite model property (Kurucz, Section 3.4, Handbook pp. 889–910, Theorem 42, p. 42 of the author's copy).

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Representability of finite simple relation algebras is undecidable](representability-of-finite-simple-relation-algebras-is-undecidable.md)
- [The n-frame of a finite simple relation algebra is a frame for a set of formulas between Kⁿ and S5ⁿ exactly when its negated frame formula is not in the set](frames-of-relation-algebras-and-logics-between-kn-and-s5n.md)
- [A finite simple relation algebra is representable exactly when its 3-frame is a p-morphic image of a universal product S5³-frame](representability-via-universal-product-frames.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, Theorem 1, p. 2, and its derivation from (∗) and Lemmas 5 and 6, p. 3.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 3.4 (Handbook pp. 889–910), Theorem 42, p. 42 of the copy.
