# Rossman's homomorphism preservation theorem in the finite

A first-order sentence is preserved under homomorphisms between finite structures exactly when it is equivalent on finite structures to an existential-positive sentence, a finite union of conjunctive queries, possibly empty; the classical preservation theorem survives the passage to finite models.

**Theorem (Rossman, 2008).** Let $\sigma$ be a finite relational vocabulary and $\varphi$ a first-order $\sigma$-sentence. Call $\varphi$ preserved under homomorphisms on finite structures if for all finite $\sigma$-structures $\mathfrak A, \mathfrak B$ with $\mathfrak A \models \varphi$ and a homomorphism $\mathfrak A \to \mathfrak B$ also $\mathfrak B \models \varphi$. Existential-positive sentences are built from atoms (including equalities), the constants $\bot$ (the empty disjunction) and $\top$ (the empty conjunction), $\wedge$, $\vee$ and $\exists$. Then $\varphi$ is preserved under homomorphisms on finite structures if and only if there is an existential-positive sentence $\psi$ such that $\mathfrak A \models \varphi \iff \mathfrak A \models \psi$ for every finite $\sigma$-structure $\mathfrak A$. Moreover, the quantifier rank of $\psi$ is bounded by a computable function of the quantifier rank of $\varphi$. ($\bot$ is needed for unsatisfiable $\varphi$, which are vacuously preserved: every closed formula built from atoms with $\wedge, \vee, \exists$ alone holds in the one-element structure in which all relations are full.) The page on the [homomorphism preservation theorem on finite structures](../../../../Logic/model-theory/locality-and-preservation-in-the-finite/homomorphism-preservation-theorem-on-finite-structures.md) states the theorem more generally, for formulas with free variables and vocabularies with constant symbols.

## Expansion

The nontrivial direction shows that a homomorphism-preserved sentence is determined by its minimal finite models, which have bounded size; the existential-positive sentence is then the disjunction of the canonical conjunctive queries of these models, and $\bot$ if there are none. Rossman proves an equirank homomorphism preservation property on all structures and a finite version via the construction of sufficiently saturated finite structures that are $q$-equivalent to given ones and admit homomorphisms of controlled form, using a game-theoretic analysis of existential-positive types.

Key unstated prerequisites needed before this node is ready for formalization:

- Canonical conjunctive queries of finite structures and minimal models
- Existential-positive types and their game characterization
- Construction of finite structures with controlled homomorphisms and bounded quantifier-rank equivalence

## Depends on

- [Unions of conjunctive queries are preserved under homomorphisms](../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md)

## Proof depends on

- [Unions of conjunctive queries are preserved under homomorphisms](../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md)
- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- B. Rossman, "Homomorphism preservation theorems", Journal of the ACM 55(3) (2008), Article 15, [doi:10.1145/1379759.1379763](https://doi.org/10.1145/1379759.1379763) (Theorem 1.7 and Section 1).
