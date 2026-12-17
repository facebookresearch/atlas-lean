# An invalid counter branch reduces the next reset scale

Let $Q$ be a finite nonempty state set with initial state $q_0\in Q$, let $c\in\{x,y\}$, and let $n,k$ be integers with $n\ge 0$ and $0\le k\le n$. Let $v$ and $v'$ be real row vectors indexed by the disjoint union of $Q$ and the four distinct labels $x^+,x^-,y^+,y^-$. Suppose $(v_{c^+},v_{c^-})=(2^{n+k},2^{n-k})$, the paired encoding of $k$ at step $n$. Assume either $k>0$ and $(v'_{c^+},v'_{c^-})=(2v_{c^-},2v_{c^+})$ (an invalid zero branch), or $k=0$ and $v'_{c^+}=v_{c^+}$ (an invalid decrement branch). For the counter reset matrix $P_c$ on these labels, right multiplication satisfies $(v'P_c)_{q_0}\le 2^n<2^{n+1}$.

## Depends on

- [Paired exponential encoding of a counter](paired-counter-encoding.md)
- [Reset matrices for the non-negative counter simulation](nonnegative-simulation-resets.md)

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", STACS 2016, LIPIcs 47, Article 11 (2016), doi:10.4230/LIPIcs.STACS.2016.11, arXiv:1506.04885v3, Appendix A, proof of Lemma 4, p. 18, Eve's branch matrices and Adam's counter-reset strategy.
