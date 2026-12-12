# Deciding whether a regular forest language is EF-definable

The two identities that characterize EF-definability can be checked on the multiplication tables of the syntactic forest algebra, so EF-definability of a regular forest language is decidable.

The automata here are those for unranked forests: a bottom-up tree automaton whose transition function is modified to cope with unbounded branching and whose acceptance condition takes account of the sequence of states at the roots of all the trees of the forest, the model whose precise definition the source leaves to the chapter cited below.

**Theorem.** There is an algorithm that decides, given such an automaton recognizing a [regular](regular-forest-languages-are-recognized-by-finite-forest-algebras.md) forest language $L$, whether $L$ is [definable in EF](temporal-logic-ef.md).

The algorithm computes the [syntactic forest algebra](syntactic-forest-algebra.md) $(H_L, V_L)$ of $L$ from the automaton and checks [the two identities](ef-definable-forest-languages.md) on the multiplication tables of $H_L$ and $V_L$. The source adds that the procedure can also be adapted to testing whether a tree language is EF-definable under tree semantics.

## Depends on

- [The temporal logic EF over forests](temporal-logic-ef.md)
- [Regular forest languages are those recognized by finite forest algebras](regular-forest-languages-are-recognized-by-finite-forest-algebras.md)

## Proof depends on

- [Forest languages definable in the temporal logic EF](ef-definable-forest-languages.md)
- [Regular forest languages are those recognized by finite forest algebras](regular-forest-languages-are-recognized-by-finite-forest-algebras.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 6, the paragraph after Theorem 6.1 (the property can be verified from the multiplication tables of $H_L$ and $V_L$, so there is a decision procedure for a language given by an automaton that recognizes it, which can be adapted to tree languages under tree semantics); Section 3, opening paragraph (the automaton model for unranked forests, a bottom-up tree automaton with a transition function altered for unbounded branching and an acceptance condition reading the sequence of states at the roots of the forest's trees, whose precise definition it leaves to the chapter below); and Section 4.2 (the syntactic morphism and algebra of a regular forest language can be computed from any automaton that recognizes it).
- M. Bojańczyk and I. Walukiewicz, "Forest algebras", in J. Flum, E. Grädel and T. Wilke (editors), *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008: the precise definition of that automaton model, as credited above; not read here.
