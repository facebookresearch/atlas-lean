# Concatenated block-list decoder

Let $C$ be a finite outer code of length $N$ over a
finite alphabet $A$, and let $f$ send its symbols to length-$m$ inner words over $B$. Both
alphabets have decidable equality. For a received table and natural budgets $e,b,E$, form at
each block the list of symbols whose inner words have at most $e$ discrepancies there.
Retain outer words matching these lists except on at most $b$ blocks, and discard any whose
concatenated word has more than $E$ discrepancies in total. The output lists outer words.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299, suggests passing inner block lists to an efficient outer list-recovery routine. Enumerating finite outer words and filtering by their total distance is the decoder defined here.
