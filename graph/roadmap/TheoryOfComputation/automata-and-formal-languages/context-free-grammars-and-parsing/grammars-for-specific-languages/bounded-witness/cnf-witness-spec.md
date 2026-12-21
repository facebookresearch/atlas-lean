# Bounded certificate from productive marking

Let $g$ be a context-free grammar over
any terminal alphabet, with an enumerated finite nonterminal type of size $N$ and decidable
nonterminal equality. Its rules have the forms $A\to BC$, $A\to a$, or $S\to\varepsilon$,
where $S$ is initial and $a$ is a terminal; if there is an empty production, $S$ occurs on
no right-hand side. Suppose the supplied list contains exactly the grammar's rules and at least
one terminal word is generated. At round $N$ the initial symbol has a word certificate in the
language of length at most $2^{\max\{N-1,0\}}$, with natural subtraction truncated at zero.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Correctness and the size bound for the finite-round marking certificate are proved here.
