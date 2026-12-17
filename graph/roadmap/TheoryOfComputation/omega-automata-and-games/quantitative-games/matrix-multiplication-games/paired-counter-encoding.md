# Paired exponential encoding of a counter

For integers $n\ge 0$ and $0\le k\le n$, the paired encoding of a counter $c$ with value $k$ after $n$ machine transitions is the ordered pair of coordinates $(c^+,c^-)=(2^{n+k},2^{n-k})$. The bound $k\le n$ applies to runs that start at zero and increase a counter by at most one per transition.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", STACS 2016, LIPIcs 47, Article 11 (2016), doi:10.4230/LIPIcs.STACS.2016.11, arXiv:1506.04885v3, Appendix A, proof of Lemma 4, p. 18.
