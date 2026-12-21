# A single table fools every circuit

For $m$ input bits and $\varepsilon>0$, suppose
$m+1\le 2^a$ and $1/\varepsilon\le 2^b$. There exists a table on $d=4+2(a+b)$ seed bits such
that every circuit of at most $m$ two-input gates has acceptance gap at most $\varepsilon$.
The proof samples a table and gives no efficient method to compute a successful one.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The source gives a big-O seed length for size-m tests; here $4+2(a+b)$ seed bits suffice when $2^a\ge m+1$ and $2^b\ge1/\varepsilon$.
