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

- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)
- [Representable diagonal-free cylindric algebras](representable-diagonal-free-cylindric-algebras.md)
- [One-sided inverses in a finite monoid are two-sided](../../../../../GroupTheory/semigroups-and-monoids/commutation-ideals-and-units/finite-monoids-are-directly-finite/one-sided-inverses-in-a-finite-monoid-are-two-si.md)
- [Maddux’s composition identities in diagonal-free cylindric algebras](maddux-composition-lemma.md)
- [Maddux’s equation of a finite set of semigroup equations](maddux-equation-of-semigroup-relations.md)
- [Modal validity in a BAO as satisfaction of a universally closed equation](../../completeness-undecidability/v-consequence-recursively-axiomatizable-proof/modal-validity-as-first-order-equation.md)
- [Every member of a variety is a subdirect product of subdirectly irreducible members](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-representation-in-a-variety.md)
- [Identities are preserved by isomorphic copies, subalgebras, homomorphic images and direct products](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/identities-are-preserved-by-class-operators.md)
- [Subdirectly irreducible diagonal-free cylindric algebras of dimension n ≥ 3 are simple](subdirectly-irreducible-df-algebras-are-simple.md)
- [In a simple diagonal-free cylindric algebra, all cylindrifications together send each nonzero element to 1](cylindrifications-in-simple-df-algebras.md)
- [If an assignment into a semigroup satisfies finitely many semigroup equations but not another, Maddux’s equation fails in a full set algebra](underivable-equations-fail-in-set-algebras.md)
- [The algebras that validate the commutator of n copies of S5 are the diagonal-free cylindric algebras](algebras-of-the-commutator-of-s5.md)
- [The algebras that validate S5ⁿ are the representable diagonal-free cylindric algebras](algebras-of-s5n.md)
- [A formula is valid in an n-frame exactly when it is valid in the algebra of all subsets of the frame](validity-in-a-frame-and-its-complex-algebra.md)

## Expansion

Remaining steps in Kurucz’s proof of Theorem 3 and its application to Theorem 1:

- Failure of the quasi-equation $Q^*$ in the monoid of functions from $\omega$ to $\omega$ (Claim 3.1).
- Validity of $Q^*$ in every finite semigroup (Claim 3.2).
- The modal translation $Q \mapsto \varphi_Q$ and its interpretation via a quotient semigroup (Lemma 4).
- Validity of $\varphi_{Q^*}$ in finite diagonal-free cylindric algebras (Corollary 5).
- The Cayley representation refuting $\varphi_{Q^*}$ in a representable algebra (Lemma 6).
- The equivalence of the finite model property of $L$ and generation of $\mathrm{Alg}\,L$ by its finite members.

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators refer to that copy: Section 1, pp. 2–3 (the finite model property, Theorem 1 and Corollary 2), and Section 2, pp. 3–6 (Theorem 3 and its proof).
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers: Section 1, p. 3 of the copy, with footnote 2 (the finite model property), and Section 3.4 (Handbook pp. 889–910), the paragraph before Theorem 43, p. 42 of the copy, which attributes the lack of the finite model property of $\mathbf{S5}^n$ to the paper above.
- For the proof dependencies: A. Kurucz, "S5 × S5 × S5 lacks the finite model property", *Advances in Modal Logic* 3 (2002), [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), Section 2, pp. 3–4 (frame validity, the two classes of algebras and the finite algebra property), p. 4 (Theorem 3 and Claims 3.1 and 3.2), pp. 4–5 (the translation, Lemma 4 and Corollary 5) and pp. 5–6 (Lemma 6).
