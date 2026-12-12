# Regular forest languages are those recognized by finite forest algebras

Forest algebras capture regularity exactly, so decidable questions about regular forest languages can be posed as questions about finite algebras.

Call a forest language $L \subseteq H_A$ *regular* when it is definable in monadic second-order logic over forests, where the nodes of a forest carry a unary predicate for each letter and the binary relations are the ancestor order and the order of siblings; this is the class recognized by the usual automata for unranked ordered forests. Then the following are equivalent:

1. $L$ is regular;
2. $L$ is recognized by a finite forest algebra, that is $L = \alpha^{-1}(X)$ for a morphism $\alpha$ from the free forest algebra $A^\Delta$ to a finite forest algebra and a subset $X$ of its horizontal monoid;
3. the [syntactic forest algebra](syntactic-forest-algebra.md) $(H_L, V_L)$ of $L$ is finite.

Moreover the syntactic morphism and syntactic forest algebra of a regular forest language can be computed from any automaton that recognizes it. Items 2 and 3 are equivalent because the syntactic algebra divides every recognizing algebra and itself recognizes $L$.

This theorem is the base of the decidable characterizations of logics over trees: a logic is characterized by properties of finite forest algebras that can be checked on the multiplication tables of $H_L$ and $V_L$. The known translation from automata to forest algebras is exponential, so such decision procedures are polynomial in the algebra but not necessarily in an automaton.

## Depends on

- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Forest algebra axioms](forest-algebra-axioms.md)
- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Homomorphisms of forest algebras](forest-algebra-homomorphisms.md)

## Proof depends on

- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Forest algebra axioms](forest-algebra-axioms.md)
- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Homomorphisms of forest algebras](forest-algebra-homomorphisms.md)

## Expansion

To be ready this needs a statement page for monadic second-order logic over unranked ordered forests (or for unranked forest automata), the analogue of the existing word page; and, as proof prerequisites, the closure of regular forest languages under Boolean operations and the translation between automata and finite forest algebras, which the sources treat as standard.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 3, opening paragraphs (regular forest languages by automata and monadic second-order logic) and Section 4.2 (a forest language is regular if and only if it is recognized by a finite forest algebra; the syntactic morphism and algebra are computable from an automaton).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 2, paragraphs "Regular forest languages" and "Logic" (regular languages are those definable in MSO with the ancestor and sibling orders) and Section 3 (regularity is recognition by a finite forest algebra, and $L$ is regular iff $(H_L, V_L)$ is finite); Section 4, proof of Corollary 4.2 (the exponential translation from automata).
