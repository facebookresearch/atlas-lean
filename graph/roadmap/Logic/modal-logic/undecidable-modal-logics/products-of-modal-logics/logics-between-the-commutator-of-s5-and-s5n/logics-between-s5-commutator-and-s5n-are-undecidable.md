# Every normal n-modal logic between the commutator of n copies of S5 and S5ⁿ is undecidable for n ≥ 3

Let $n \ge 3$ and let $L$ be a [normal modal logic](../../completeness-undecidability/normal-polymodal-logic.md) in the modal signature $\{0, \dots, n-1\}$, with boxes $\Box_0, \dots, \Box_{n-1}$, such that

$$
[\mathbf{S5}, \dots, \mathbf{S5}] \subseteq L \subseteq \mathbf{S5}^n,
$$

where $[\mathbf{S5}, \dots, \mathbf{S5}]$ is the commutator of $n$ copies of $\mathbf{S5}$ and $\mathbf{S5}^n$ the product of $n$ copies of $\mathbf{S5}$, the logic of the products of $n$ equivalence frames, as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). Then $L$ is undecidable.

Here $\mathbf{S5}$ is the normal modal logic with the [extra axioms of S5](../../../normal-modal-logics/s5.md), and the boxes are indexed from $0$ as in the sources. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

Kurucz states, as Theorem 43, that for $n \ge 3$ every $n$-modal logic $L$ with $[\mathbf{S5}, \dots, \mathbf{S5}] \subseteq L \subseteq \mathbf{S5}^n$ is undecidable, and attributes the result to Maddux, who proved it in the algebraic setting of diagonal-free cylindric algebras by a reduction of the word problem for semigroups (Kurucz, Section 3.4, Handbook pp. 889–910, Theorem 43 and the paragraph before it, p. 42 of the author's copy). In that chapter an $n$-modal logic is a set of formulas that contains the classical tautologies and the axioms $\mathrm{K}$ for each box and is closed under substitution, modus ponens and necessitation, and only normal modal logics are considered (Kurucz, Section 1, p. 3 of the author's copy, with its footnote 1).

Kurucz also states: "It follows from algebraic results of Maddux that every multi-modal logic $L$ such that $[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}] \subseteq L \subseteq \mathbf{S5}^n$ is undecidable, whenever $n \ge 3$." (Kurucz 2002, abstract, p. 1), and: "It follows from the algebraic results of [7] that every $n$-modal logic between $[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}]$ and $\mathbf{S5}^n$ is undecidable (see also section 2 below for the technique of [7])." (Kurucz 2002, p. 2), where [7] is Maddux's paper (p. 7). The sources fix no coding of formulas; the page adds the coding.

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Commutator](../../commutator.md)
- [Product Logic](../../product-logic.md)
- [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md)
- [Extra axioms of S5](../../../normal-modal-logics/s5.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The equational theory of every variety between RDfₙ and Dfₙ is undecidable for n ≥ 3](equational-theories-between-rdf-and-df-are-undecidable.md)
- [The algebras that validate the commutator of n copies of S5 are the diagonal-free cylindric algebras](algebras-of-the-commutator-of-s5.md)
- [The algebras that validate S5ⁿ are the representable diagonal-free cylindric algebras](algebras-of-s5n.md)
- [Every normal polymodal logic is complete with respect to Boolean algebras with operators](../../completeness-undecidability/normal-polymodal-logics-are-algebraically-complete.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section, with its page range in the Handbook where known, then the page of that copy: Section 1, p. 3 of the copy (modal logics and footnote 1), and Section 3.4 (Handbook pp. 889–910), Theorem 43 and the paragraph before it, p. 42 of the copy.
- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators and quotes refer to that copy: the abstract, p. 1, and Section 1, p. 2.
- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191) (the original source, through the pages it links); read in a scan of the published pages.
