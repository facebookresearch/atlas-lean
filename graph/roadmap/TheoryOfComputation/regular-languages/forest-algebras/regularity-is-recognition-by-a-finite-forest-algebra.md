# A forest language is regular if and only if a finite forest algebra recognizes it

Forest algebras capture regularity exactly: a forest language is regular precisely when it is the preimage of a set under a morphism into a finite forest algebra.

Let $A$ be a finite alphabet and $L \subseteq H_A$ a forest language. Then $L$ is [regular](regular-forest-languages.md) if and only if it is recognized by a finite [forest algebra](forest-algebra.md): there are a finite forest algebra $(H, V)$, a morphism $\alpha$ from the free forest algebra $A^\Delta$ to $(H, V)$ and a subset $X \subseteq H$ with $L = \alpha^{-1}(X)$.

## Depends on

- [Regular forest languages](regular-forest-languages.md)
- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Expansion

This node still needs its proof broken down. The sources state the equivalence without proof, one of them calling it easy to show. The pages to add are:

- the forest automaton model for unranked ordered forests: a modification of the bottom-up tree automaton whose transition function copes with unbounded branching and whose acceptance condition looks at the sequence of states at the roots of the trees of the forest. Bojańczyk, Straubing and Walukiewicz refer for its precise definition to Bojańczyk and Walukiewicz, "Forest algebras", in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008, pp. 107–132, Section 3.3;
- the equivalence of monadic second-order definability and recognition by forest automata, which Bojańczyk, Segoufin and Straubing credit to Comon et al., *Tree automata techniques and applications*, Chapter 8. That chapter proves, for unranked trees with the child and next-sibling relations, that a language is definable in weak monadic second-order logic if and only if it is recognizable (Section 8.4, Theorem 8.4.2). The translation from sentences to automata uses the closure of the languages that forest automata recognize under Boolean operations and under projection (Section 8.3.3, Theorems 8.3.8 and 8.3.9);
- the translation between forest automata and finite forest algebras: Bojańczyk and Walukiewicz prove that a forest language is recognized by a finite forest algebra if and only if some forest automaton accepts it (Section 3.3, Proposition 3.19), and Bojańczyk, Segoufin and Straubing note that the translation from automata into forest algebras is exponential.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2, first paragraph ("A forest language is regular if and only if it is recognized in this fashion by a finite forest algebra", recognition being $L = \alpha^{-1}(X)$ for a homomorphism $\alpha \colon A^\Delta \to (H, V)$ and a subset $X$ of $H$).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph "Forest algebras" ("It is easy to show that a forest language is regular if and only if it is recognized by a finite forest algebra").
