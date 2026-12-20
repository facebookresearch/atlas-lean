# A short word in every nonempty CNF language

Suppose a grammar over any terminal
alphabet has a finite nonterminal type of cardinality $N$. Its productions are binary pairs of
nonterminals, single terminals, or an empty output from the start symbol only; when the empty
production
exists, the start symbol is absent from all outputs. If the language contains a word, it
contains one of length at most $2^{\max\{N-1,0\}}$ (subtraction on naturals stops at zero).

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction to Theory of Computation*, 29 August 2024, Lemma 3.8.2, p. 125, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a nonempty word derived in Chomsky normal form, the authors bound its length by $2^{h-1}$ for a parse tree of edge height $h$. The bounded witness in terms of the number of nonterminals, including the empty-word case, is proved here.
