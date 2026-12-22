# Existence of non-explicit pseudorandom generators

There is an absolute $C>0$ such that
for positive circuit size bound $T$, error $\varepsilon>0$, output length $m\le T$, and seed
length $\ell>C(\log_2 T+\log_2(1/\varepsilon))$, a function from $\ell$ bits to $m$ bits
fools every single-output NAND circuit with at most $T$ gates: its acceptance probabilities
on a uniform seed's image and on a uniform $m$-bit input differ by strictly less than
$\varepsilon$. The same generator works for every circuit. No efficiency of the generator
is asserted.

## Sources

- B. Barak, [*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023, Definition 20.9, p. 571, and Lemma 20.12, p. 577 (not read; unverified).
