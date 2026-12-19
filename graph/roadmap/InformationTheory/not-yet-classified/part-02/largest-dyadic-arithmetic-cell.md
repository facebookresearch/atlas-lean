# The shallowest dyadic cell in an arithmetic-coding interval needs at most one extra level

Let disjoint half-open cells $[l_i,l_i+p_i)$ in $[0,1)$ have positive widths summing to one.
Put $h_i=\lceil\log_2(1/p_i)\rceil$. The smallest usable binary depth is $h_i$ if the
leftmost candidate at that depth fits, and $h_i+1$ otherwise. At the chosen depth $k_i$ the
leftmost numerator is $\lceil 2^{k_i}l_i\rceil$. Its padded binary words form a prefix code,
and their expected length is between the entropy in bits and that entropy plus two bits.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §13.1, (13.1)–(13.2), pp. 245–246, defines the largest contained dyadic cell with a leftmost tie break. Exercise II.13(c,f), p. 268, asks to verify prefix coding and the length bounds. The explicit two-depth test for real disjoint cells is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
