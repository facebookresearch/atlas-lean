# Relative computable categoricity is equivalent to a c.e. Scott family of existential formulas

Relative computable categoricity is a computational property, yet it has an exact syntactic description: the structure, after naming finitely many parameters, has a computably enumerable list of existential formulas that pins down every tuple up to automorphism.

**Scott families.** Let $\mathcal A$ be a countable $\tau$-structure. The *automorphism orbit* of a tuple $\bar a$ is $\operatorname{orb}_{\mathcal A}(\bar a) = \{\bar b : \text{some automorphism of } \mathcal A \text{ maps } \bar a \text{ to } \bar b\}$. An *$\exists$-formula* is a finitary formula $\exists \bar y\, \varphi(\bar x, \bar y)$ with $\varphi$ quantifier-free. A *Scott family* for $\mathcal A$ is a set $S$ of formulas such that every finite tuple of $\mathcal A$ satisfies some formula of $S$, and any two tuples satisfying the same formula of $S$ are automorphic. A Scott family is *c.e.* if the set of indices of its formulas is computably enumerable, and $\mathcal A$ is *effectively $\exists$-atomic* if it has a c.e. Scott family of $\exists$-formulas. For a finite tuple $\bar a$, $(\mathcal A, \bar a)$ is the expansion of $\mathcal A$ by constants naming $\bar a$.

**Theorem (Ash, Knight, Manasse and Slaman; Chisholm).** Let $\mathcal A$ be a computable structure. The following are equivalent:

1. $\mathcal A$ is relatively computably categorical;
2. there is a finite tuple $\bar a$ of elements of $\mathcal A$ such that $(\mathcal A, \bar a)$ is uniformly computably categorical;
3. there is a finite tuple $\bar a$ of elements of $\mathcal A$ such that $(\mathcal A, \bar a)$ is effectively $\exists$-atomic.

The notions in items 1 and 2 are those of [computably categorical structures](computably-categorical-structure.md).

**About the proof.** Items 2 and 3 are equivalent by Ventsov's theorem: a computable structure is effectively $\exists$-atomic if and only if it is uniformly relatively computably categorical, if and only if it is uniformly computably categorical. Item 2 gives item 1 by choosing, non-uniformly, the image of $\bar a$ in an arbitrary copy. The substantial direction is from 1 to 3. One takes an enumeration of $\mathcal A$ that is 2-generic relative to $\mathcal A$, pulls $\mathcal A$ back along it to a copy $\mathcal B$, and fixes a computable operator $\Gamma$ such that $\Gamma^{D(\mathcal B)}$ is an isomorphism $\mathcal B \to \mathcal A$. A forcing argument yields a finite tuple $\bar p$ forcing $\Gamma$ to behave as an isomorphism. For tuples extending $\bar p$, the finite diagram on which $\Gamma$ converges then determines the automorphism orbit over $\bar p$. Searching for such convergent computations produces the required c.e. family of $\exists$-formulas with parameters $\bar p$.

## Depends on


- [Computably categorical structures](computably-categorical-structure.md)
- [Effective existential atomicity](effective-existential-atomicity.md)

## Proof depends on


- [Computably categorical structures](computably-categorical-structure.md)
- [Uniform computable categoricity implies effective existential atomicity](uniform-categoricity-implies-atomicity.md)
- [Deciding blocked inputs gives dense convergence extensions](generic-input-convergence-density.md)

## Expansion

- Ventsov’s theorem (Theorem III.18): uniform computable categoricity implies effective existential atomicity by the finite-oracle argument. The converse through uniform relative computable categoricity still requires the uniform back-and-forth construction from a c.e. Scott family (Observation III.14 and Lemma III.15), followed by restriction to computable copies.
- Generic enumerations and pull-back presentations (Definitions IV.15 and V.21): the definitions and the 2-genericity facts used in Claim VIII.4.1 remain prerequisites. The input-convergence lemma supplies the density step for totality. The full claim still requires a prefix excluding finite diagram disagreements and, above each extension of that prefix, a completion for which the computed map is onto as well as total and diagram-preserving.

## Sources

- [A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, draft of Part 1 compiled June 25, 2019, posted by the author](https://math.berkeley.edu/~antonio/CSTpart1.pdf): Definitions III.1–III.3 (pp. 35–36); Definition III.17 and Theorem III.18 (Ventsov), p. 41; Theorem VIII.4 with its proof and Claims VIII.4.1–VIII.4.2 (pp. 125–129), attributed there to Ash–Knight–Manasse–Slaman (1989, Theorem 4) and Chisholm (1990, Theorem V.10). Published edition: Perspectives in Logic, Cambridge University Press, 2021, [doi:10.1017/9781108525749](https://doi.org/10.1017/9781108525749); numbering and pages were checked in the posted draft only.
