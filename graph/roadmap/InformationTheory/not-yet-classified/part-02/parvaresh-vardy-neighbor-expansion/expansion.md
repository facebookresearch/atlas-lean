# PV vertex expansion for every size up to the digit-box limit

Let a finite field of
size $q$ with decidable equality carry a monic irreducible polynomial $E$ of degree $n$.
Choose natural $h,m$ and a set of $K≤h^m$ distinct messages of degree below $n$. Every
message has exactly $q$ distinct neighbors. Their union has size at least
$K\max(0,q-nmh)$; in fact the loss per message is at most
$m\max(0,h-1)\max(0,n-1)$. No restriction to $K=h^m$ is needed.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.4, Theorem 5.34 and proof, pp. 156–157: the book proves q−nmh expansion for all K≤h^m, restricting to the first K monomials for smaller sets. Here a determinant reducing to Vandermonde gives the sharper loss m(h−1)(n−1) with clipped natural differences and recovers max(0,q−nmh).
