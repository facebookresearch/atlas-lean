# Exact lookup-table total and predecessor bound

With distinct nodes in a field of
order $q$, assign a block intersecting the reference block in $j$ positions a full table of
$2^j$ entries. Summing these costs over every other message, then adding the self cost
$2^ℓ$, gives $\sum_{i=0}^ℓ {ℓ\choose i}q^{\max(0,a-i)}$. Consequently any predecessor set
which excludes the reference message costs at most that sum minus $2^ℓ$. This subtraction
is exact; this counts table entries rather than circuit gates or running time.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.4, Construction 7.23, p. 234 and proof of Theorem 7.24, p. 235, use tables on shared positions. The finite sum and self-term correction are derived here.
