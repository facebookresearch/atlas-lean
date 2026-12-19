# Michel's lower bound for complementing Büchi automata

For every $n \ge 1$ there is an $\omega$-language $L_n$ over the alphabet $\{1, \dots, n, \#\}$ that is recognized by a nondeterministic
[Büchi automaton](../emptiness-of-b-chi-automata/mem-language-iff.md) with exactly $n + 2$ [states](state.md), while every finite nondeterministic Büchi automaton recognizing its complement
$\{1, \dots, n, \#\}^\omega \setminus L_n$ has at least $n!$ states (Michel).

## Sources

- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): Theorem 5.8 and its proof, credited to an unpublished example of M. Michel (1988).
