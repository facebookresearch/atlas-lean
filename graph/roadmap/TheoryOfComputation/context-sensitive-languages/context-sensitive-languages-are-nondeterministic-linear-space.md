# Context-sensitive languages are nondeterministic linear space

A language of nonempty words is context-sensitive exactly when it is accepted in nondeterministic linear space.

**Theorem (Kuroda).** Let $T$ be a finite alphabet and $L \subseteq T^+$ a language of nonempty words over $T$. Then $L$ is the [language](context-sensitive-grammars/language.md) of a [context-sensitive grammar](context-sensitive-grammars/is-context-sensitive.md) with terminal set $T$ and finitely many nonterminals if and only if $L \in$ [$\mathrm{NSPACE}_T(n)$](../complexity-classes/time-and-space-complexity-classes/nondeterministic-space-over-a-finite-alphabet.md), the class of languages over $T$ accepted in nondeterministic space $O(n)$.

## Depends on

- [Context-sensitive grammar](context-sensitive-grammars/is-context-sensitive.md)
- [Language of an unrestricted grammar](context-sensitive-grammars/language.md)
- [Nondeterministic space over a finite alphabet](../complexity-classes/time-and-space-complexity-classes/nondeterministic-space-over-a-finite-alphabet.md)

## Expansion

A good expansion splits the theorem along Kuroda's characterization by [linear bounded automata](linear-bounded-automata/linear-bounded-automaton.md):

- every context-sensitive grammar has a linear bounded automaton accepting its language, which [Every context-sensitive grammar over a finite alphabet has an LBA recognizing it](csg-implies-lba.md) states;
- conversely, the [grammar of a linear bounded automaton](linear-bounded-automata/lba-grammar.md) [is context-sensitive](linear-bounded-automata/lba-grammar-context-sensitive.md) and generates exactly the nonempty words the automaton accepts; the inclusion [If the LBA accepts a nonempty word, the grammar derives it](linear-bounded-automata/lba-accepts-implies-grammar-derives.md) is stated, and the reverse inclusion, as well as the passage between the automaton's tape alphabet and the terminal alphabet $T$, is not;
- a language of nonempty words over $T$ is accepted by a nondeterministic linear bounded automaton exactly when it lies in $\mathrm{NSPACE}_T(n)$: a linear bounded automaton is a machine in space $n + 1$, and a machine in space $O(n)$ is simulated within the cells of its input by linear space compression; neither direction is on the graph.

## Sources

- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988, doi:[10.1137/0217058](https://doi.org/10.1137/0217058); read in the author's version <https://people.cs.umass.edu/~immerman/pub/space.pdf>: the proof of Corollary 1 ("Kuroda showed in 1964 that CSL = NSPACE[n]").
- S.-Y. Kuroda, "Classes of languages and linear-bounded automata", *Information and Control* 7(2):207–223, 1964, doi:[10.1016/S0019-9958(64)90120-2](https://doi.org/10.1016/S0019-9958(64)90120-2) (cited by the source above; not read here).
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Section 9.3, Theorems 9.5 and 9.6 (context-sensitive grammars and linear bounded automata), cited by the pages above (not read here).
