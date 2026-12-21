# Uniform marginals and almost independent output pairs

Let $F$ be a finite field
labeled by $s=m+w$ bits. Read each $n$-bit input in $k$ blocks of $s$ bits, padding as needed
with $n≤ks$. For $ε≥0$ suppose $k-1≤ε2^w$, using zero if $k=0$. Uniformly sampling the $3s$
seed bits makes each output uniform on $m$ bits. For distinct inputs and any two target
outputs, the joint point probability is at most $(1+ε)/2^{2m}$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; asks for the pointwise upper bound, not a TV bound. Here uniform marginals and the pair bound follow when k−1≤ε2ʷ and the packing does not truncate.
