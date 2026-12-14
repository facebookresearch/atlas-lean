# A finite clock test for labeled exits

For a nonempty finite set of live
states and a finite label alphabet, let $J_n$ be the exit mass vector after $n$ transient
steps, and $m_n$ its total. A given label profile satisfies $J_n=m_nq$ at every time exactly
when it does so for the first as many bins as there are live states. If any bin has a nonzero
label mass, at least one such bin occurs in this prefix. Any prefix bin of nonzero total
identifies the only possible time-independent profile by normalization. The identities also
apply to signed weights; for probabilities a zero-total bin makes no conditional assertion.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan describes the powers of walk matrices. The labeled stopping experiment and dimension-bounded test are proved here.
