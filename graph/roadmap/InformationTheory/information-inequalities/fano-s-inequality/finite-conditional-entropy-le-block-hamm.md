# Block Hamming conditional-entropy bound

Let $p$ be the joint law of words $(X,Y)$ on a
finite alphabet of $q\ge2$ letters, with words of length $n$. Write $\delta$ for the expected
fraction of unequal positions (zero when $n=0$) and $h_2$ for binary entropy in bits. Then
$H(X\mid Y)\le n[h_2(\delta)+\delta\log_2(q-1)]$ in bits.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §6.4, Proposition 6.6, (6.7), pp. 112–113, gives the conditional entropy bound for a positive block length and the actual mean symbol error rate. This formulation uses bits and also proves the empty-block case, taking the mean error to be zero. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
