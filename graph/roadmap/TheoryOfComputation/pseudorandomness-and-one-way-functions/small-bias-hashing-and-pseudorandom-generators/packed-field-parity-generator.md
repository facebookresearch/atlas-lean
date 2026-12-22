# A packed small-bias generator from two uniform field elements

Let $K$ be a finite field over the binary field with binary basis $e_0,\ldots,e_{l-1}$.
For independent uniform $a,b\in K$, output the $ml$ bits $\phi(ba^i e_j)$ for $0\le i\lt m$
and $0\le j\lt l$, using any nonzero binary linear functional $\phi$. For any nonzero binary
mask $w$, form $P(X)=\sum_i(\sum_j w_{ij}e_j)X^i$. The bias of the selected parity
(probability of zero minus probability of one) equals the fraction of roots of $P$ in $K$;
it lies between zero and $\max\{m-1,0\}/|K|$. Equivalently, twice the number of odd outputs
plus $|K|$ times the root count is exactly $|K|^2$, counting ordered seed pairs.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 6.30, pp. 153–154, constructs a small-bias multiset. Exercise 6.23(a–b), p. 166, asks for a lower polynomial degree and a basis-packed modification. The count with zero-based powers and an arbitrary nonzero binary linear functional is proved here.
