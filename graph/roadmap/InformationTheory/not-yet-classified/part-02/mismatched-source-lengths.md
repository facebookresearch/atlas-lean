# Rank and Shannon lengths under model mismatch

List a finite alphabet of $N$ letters in decreasing order of their positive design probabilities
$p_i$, starting at index zero. The true law $q$ can have zeros. For the binary injective rank
code, assigning length $\lfloor\log_2(i+1)\rfloor$ to letter $i$, the mean length under $q$
is at most $H(q)+D(q\Vert p)$. For the binary Shannon lengths $\lceil-\log_2 p_i\rceil$ the
mean lies between this same quantity and one bit more. Both entropy and divergence use bits;
zero-weight terms are zero. Ties in design probability may be ordered arbitrarily.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part II, Exercise II.10(a–b), p. 267. The exercise asks for mismatched expected lengths of the discrete rank compressor and Shannon code in bits. The positive finite design-law version using an ordered index set, including true laws with zero masses, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
