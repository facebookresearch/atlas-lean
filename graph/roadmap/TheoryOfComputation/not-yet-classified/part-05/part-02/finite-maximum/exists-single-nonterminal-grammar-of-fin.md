# One nonterminal suffices for any finite language

For a finite language $L$ over any terminal alphabet there exists an ordinary context-free
grammar generating exactly $L$, whose only nonterminal is the initial symbol $S$. Its rules
are exactly $S\to w$ for $w\in L$, regarding the letters of $w$ as terminal symbols. This
allows an empty production when $\varepsilon\in L$ and no productions when $L=\varnothing$.
The grammar is not required to be in Chomsky normal form.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, Exercise 3.11, second part, p. 136, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for a grammar with one variable for a finite language. The grammar with one start production per word and its correctness, including the empty cases, are supplied here.
