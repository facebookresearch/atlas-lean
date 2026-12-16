# No normal n-modal logic between the commutator of n copies of S5 and S5ⁿ has the finite model property, for n ≥ 3

Let $n \ge 3$ and let $L$ be a [normal modal logic](../../completeness-undecidability/normal-polymodal-logic.md) in the modal signature $\{0, \dots, n-1\}$ with $[\mathbf{S5}, \dots, \mathbf{S5}] \subseteq L \subseteq \mathbf{S5}^n$, where the commutator $[\mathbf{S5}, \dots, \mathbf{S5}]$ and the product logic $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md). Then $L$ does not have the finite model property: there is an $n$-modal formula $\varphi \notin L$ that is valid in every finite $n$-frame that is a frame for $L$. In particular $\mathbf{S5}^n$ lacks the finite model property.

## Remarks

The source's claims beyond the statement above. Kurucz defines the finite model property through finite models of $L$ that refute each formula outside $L$, notes that this amounts to asking for finite frames for $L$ that refute it, citing Chagrov and Zakharyaschev, Theorem 8.47, and states the case of $\mathbf{S5}^3$ as his Corollary 2 (Kurucz 2002, Section 1, pp. 2–3). Kurucz's Handbook chapter defines the finite model property in the same frame form, a logic being the logic of its finite frames, and notes that this is equivalent to its being the logic of its finite models (Kurucz, *Combining modal logics*, Section 1, p. 3 of the author's copy, with footnote 2). The page states the property in frame form.

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Commutator](../../commutator.md)
- [Product Logic](../../product-logic.md)
- [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Expansion

Kurucz proves the theorem in algebraic form, as his Theorem 3: for every variety $\mathcal{V}$ with $\mathrm{RDf}_n \subseteq \mathcal{V} \subseteq \mathrm{Df}_n$ there is an $n$-modal formula that is valid in every finite member of $\mathrm{Df}_n$ and fails in some member of $\mathrm{RDf}_n$ (pp. 4–6). The proof takes the semigroup quasi-equation $Q^*$, saying that an element $x$ with a right inverse $y$ in a monoid with identity $e$ satisfies $y \circ x = e$; it fails in the monoid of functions from $\omega$ to $\omega$ under composition (Claim 3.1) and holds in every finite semigroup (Claim 3.2). A modal form of Maddux's lemma (Lemma 4) turns quasi-equations into $n$-modal formulas $\varphi_Q$; since subdirectly irreducible members of $\mathrm{Df}_n$ are simple, $\varphi_{Q^*}$ holds in every finite member of $\mathrm{Df}_n$ (Corollary 5), and a Cayley representation of a monoid in the algebra of all subsets of $S^n$ refutes it in a member of $\mathrm{RDf}_n$ (Lemma 6). The transfer to frames uses that a logic has the finite model property exactly when the finite members of its variety of algebras generate that variety (p. 4, citing Chagrov and Zakharyaschev). A good expansion gives each of these steps a page, linking [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md), [Representable diagonal-free cylindric algebras](representable-diagonal-free-cylindric-algebras.md), [Maddux’s composition identities in diagonal-free cylindric algebras](maddux-composition-lemma.md), [Subdirectly irreducible diagonal-free cylindric algebras of dimension n ≥ 3 are simple](subdirectly-irreducible-df-algebras-are-simple.md), [The algebras that validate the commutator of n copies of S5 are the diagonal-free cylindric algebras](algebras-of-the-commutator-of-s5.md) and [The algebras that validate S5ⁿ are the representable diagonal-free cylindric algebras](algebras-of-s5n.md).

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators refer to that copy: Section 1, pp. 2–3 (the finite model property, Theorem 1 and Corollary 2), and Section 2, pp. 3–6 (Theorem 3 and its proof).
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers: Section 1, p. 3 of the copy, with footnote 2 (the finite model property), and Section 3.4 (Handbook pp. 889–910), the paragraph before Theorem 43, p. 42 of the copy, which attributes the lack of the finite model property of $\mathbf{S5}^n$ to the paper above.
