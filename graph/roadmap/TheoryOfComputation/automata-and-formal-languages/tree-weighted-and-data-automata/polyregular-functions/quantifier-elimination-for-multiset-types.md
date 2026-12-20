# Quantifier elimination for multiset types by a non-copying surjection

Every multiset type is the image, under a labelling, of another multiset type on which first-order formulas of bounded quantifier rank become quantifier-free.

The *quantifier rank* of a first-order formula is the largest nesting depth of its quantifiers. A [first-order interpretation](first-order-interpretation-with-components.md) $f \colon \Gamma \to \Sigma$ is *non-copying* when it has one component, of dimension one, so that the universe of $f(A)$ is a subset of the universe of $A$, and *surjective* when every structure of $\Sigma$ is isomorphic to $f(A)$ for some $A \in \Gamma$.

**Lemma (Bojańczyk and Klin).** For every [multiset type](multiset-types.md) $\Sigma$ and all integers $r, n \ge 0$, there are a multiset type $\Gamma$ and a surjective non-copying interpretation $f \colon \Gamma \to \Sigma$ with the following property. For every first-order formula $\varphi(x_1, \dots, x_n)$ of quantifier rank at most $r$ over the vocabulary of $\Sigma$, there is a quantifier-free formula $\psi(x_1, \dots, x_n)$ over the vocabulary of $\Gamma$ such that, for every structure $A \in \Gamma$ and every tuple $\bar a \in A^n$,

$$A, \bar a \models \psi \iff \text{every element of } \bar a \text{ is in the universe of } f(A) \text{ and } f(A), \bar a \models \varphi.$$

The source states the lemma for "rank-$r$" formulas and applies it with $r$ the largest quantifier rank among the formulas of the interpretations involved.

## Depends on

- [Multiset types as classes of structures](multiset-types.md)
- [First-order interpretation with components](first-order-interpretation-with-components.md)

## Proof depends on

None.

## Informally uses

- [Ehrenfeucht–Fraïssé theorem](../../../computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 6.1 (non-copying interpretations, quantifier rank), Lemma 6.2 and footnote 3 (surjective); Section 6.2, the paragraph that applies Lemma 6.2 (with $r$ the largest quantifier rank of the formulas used); Appendix C (the proof, by induction on the type, using $r$-round Ehrenfeucht–Fraïssé games).
