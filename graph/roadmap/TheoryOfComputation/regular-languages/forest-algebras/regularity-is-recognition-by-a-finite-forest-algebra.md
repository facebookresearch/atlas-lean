# A forest language is regular if and only if a finite forest algebra recognizes it

Forest algebras capture regularity exactly: a forest language is regular precisely when it is the preimage of a set under a morphism into a finite forest algebra.

Let $A$ be a finite alphabet and $L \subseteq H_A$ a forest language. Then $L$ is [regular](regular-forest-languages.md) if and only if it is recognized by a finite [forest algebra](forest-algebra.md): there are a finite forest algebra $(H, V)$, a morphism $\alpha$ from the free forest algebra $A^\Delta$ to $(H, V)$ and a subset $X \subseteq H$ with $L = \alpha^{-1}(X)$.

## Depends on

- [Regular forest languages](regular-forest-languages.md)
- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Expansion

The sources state this equivalence without proof, one of them calling it easy to show. A proof would need a precise unranked forest automaton model, the closure of the regular forest languages under Boolean operations, and the translation between automata and finite forest algebras, which the sources only mention in passing; each gets a page once a source settles it.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2, first paragraph ("A forest language is regular if and only if it is recognized in this fashion by a finite forest algebra", recognition being $L = \alpha^{-1}(X)$ for a homomorphism $\alpha \colon A^\Delta \to (H, V)$ and a subset $X$ of $H$).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph "Forest algebras" ("It is easy to show that a forest language is regular if and only if it is recognized by a finite forest algebra").
