# Exact list decoding from outer list recovery

Fix natural $N>0,m,e,b,E,\ell,L$ with
$E<(b+1)(e+1)$. The outer code $C$ consists of length-$N$ words over a finite
alphabet $A$. The inner encoder injects $A$ into words of length $m$. Both alphabets have
decidable equality. Every inner Hamming ball of radius $e$ contains at most $\ell$ encoded
symbols. For arbitrary lists of at most $\ell$ symbols per outer coordinate, assume at most
$L$ words of $C$ disagree with the lists in at most $b$ blocks. Equivalently, the permitted
fraction of missed lists is $b/N$.
For every received table, block-list decoding returns exactly the outer words whose encodings
have at most $E$ symbol discrepancies across all blocks. The list has size at most $L$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299, asks for product rate and efficient binary decoding from $1/2-2\alpha$ errors when $1-\beta>\alpha$. Here the separate finite condition $E<(b+1)(e+1)$ proves exact membership and the list-size bound; no implication from the printed parameter condition or runtime bound is proved.
