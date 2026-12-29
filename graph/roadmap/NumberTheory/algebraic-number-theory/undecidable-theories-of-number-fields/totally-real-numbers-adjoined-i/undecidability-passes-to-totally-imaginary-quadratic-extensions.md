# For a totally real field closed under square roots, undecidability of its ring of integers passes to the rings of integers of its totally imaginary quadratic extensions

Fields are subfields of a fixed algebraic closure $\overline{\mathbb Q}$ of $\mathbb Q$ and may have infinite degree over $\mathbb Q$. A field is *totally real* when every embedding into $\mathbb C$ has real image, and *totally imaginary* when none does; an algebraic number is totally real when every root of its minimal polynomial over $\mathbb Q$ is real. For a field $F$, $\mathcal O_F$ is its ring of integers, the integral closure of $\mathbb Z$ in $F$. A subset $X\subseteq\mathcal O_F$ is *existentially definable* in $\mathcal O_F$ when there is an existential formula $\varphi(x)$ of the language of rings $\{+,\cdot,0,1\}$, without parameters, such that $X=\{\alpha\in\mathcal O_F:\mathcal O_F\models\varphi(\alpha)\}$. An *existential sentence* is a sentence $\exists x_1\cdots\exists x_n\,\psi$ of the language of rings with $\psi$ quantifier-free and without parameters. Sentences are coded by natural numbers through a fixed Gödel numbering under which forming formulas and taking them apart are primitive recursive, so that encoding and decoding are primitive recursive; the *existential theory* of a ring is the set of codes of the existential sentences true in it, and its *first-order theory* is the set of codes of all sentences of the language true in it.

**Lemma (Springer).** Suppose that $K$ is a totally real field closed under square roots, that is, containing every totally real $\alpha\in\overline{\mathbb Q}$ whose square is in $K$, and that $L$ is a quadratic extension of $K$ that is totally imaginary. If no multi-stack machine decides the existential theory of $\mathcal O_K$, then none decides the existential theory of $\mathcal O_L$; and if no multi-stack machine decides the first-order theory of $\mathcal O_K$, then none decides the first-order theory of $\mathcal O_L$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../number-fields-embeddings/ring-of-integers.md)
- [Reality at every embedding](../../number-fields-embeddings/totally-real-fields/reality-at-every-embedding.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Complete theory of a first-order structure](../../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rings of integers of totally real fields closed under square roots are existentially definable in totally imaginary quadratic extensions](rings-of-integers-closed-under-square-roots-definable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds pages for the relativization of a formula of the language of rings to a subring defined by an existential formula without parameters, with its semantics, and for the computable translation of sentences that it gives, and links them here.

## Sources

- Caleb Springer, "Definability and decidability for rings of integers in totally imaginary fields", *Bulletin of the London Mathematical Society* 56(1), 2024, pp. 306–318, doi:[10.1112/blms.12933](https://doi.org/10.1112/blms.12933) (not read; unverified); read in arXiv:2207.00140v3, <https://arxiv.org/abs/2207.00140v3>, licensed CC BY 4.0, whose numbering and page numbers are used: Section 1.2, the definition of a totally real field closed under square roots, p. 2; Section 3, Theorem 3.5, p. 7. Springer asserts the lemma (Section 4, first paragraph, p. 8); the proof is derived here.
