# Maximum word length in a finite CNF language

Let a context-free grammar have $N$ nonterminals, with $N$ finite, and an arbitrary terminal
alphabet. Each production yields either two nonterminals or a single terminal, except that
the initial symbol $S$ may have an empty production if $S$ never occurs in a right-hand side.
If the generated language is finite, each of its words $w$ satisfies
$|w|\le 2^{\max\{N-1,0\}}$, where natural subtraction is truncated at zero. The bound includes
the empty word when generated; the language itself need not be nonempty.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, Exercise 3.11, first part, p. 136, and Lemma 3.8.2, p. 125, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a finite language of positive maximum length $k$, the exercise asks for more than $\log_2 k$ variables in CNF. The lemma bounds a nonempty yield by $2^{h-1}$ for tree height $h$ in edges. The per-word bound in terms of the nonterminal count, including empty words when allowed, is proved here.
