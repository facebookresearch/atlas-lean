# A narrow DNF usually becomes constant under an independent restriction

Consider a disjunction of finitely many conjunctions on $n$ Boolean variables. Each term
specifies values on at most $w$ distinct positions, with $w\ge1$. Independently at each
position leave a variable free with probability $p\in[0,1]$, otherwise fix it to a fair
bit. The probability that some completions accept and others reject is at most $3pw$,
regardless of the number of terms or of overlaps among them.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The Baby Switching Lemma, p. 100, states the nonconstant-restriction bound with factor five. Exercise 4.19, p. 110, asks for the factor-three DNF improvement. The $3pw$ bound for the stated terms and closed retention interval is proved here.
