# Counting all small output tests gives a second advice bound

Write $N,M,D,K$ for
the number of rows, output symbols, seeds and advice values. Suppose $0\lt D\le t\le M$, with
$M>0$ and $t<(1-e)M$, and advice covers all distinguished rows. Then
$N\binom{M-D}{t-D}\le K\binom Mt$. More precisely, each row with $r$ distinct outputs
contributes $\binom{M-r}{t-r}$ to the left-hand count. The differences here are exact since
$r\le D\le t\le M$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Proposition 7.72, pp. 266–267, and p. 269; the source bounds the list for each test; counting all t-subsets containing a row support gives the binomial inequality here for D≤t<(1−ε)M.
