# A state reset annihilates a product with zero state columns

Let $Q$ be a finite nonempty state set with initial state $q_0\in Q$, and let $S=Q\sqcup\{x^+,x^-,y^+,y^-\}$, where the four counter labels are distinct. Let $P_{\mathrm{st}}$ be the state reset matrix for $(Q,q_0)$, with rows and columns indexed by $S$: for every real row vector $v$ indexed by $S$, the row $vP_{\mathrm{st}}$ has entry $\sum_{q\in Q}v_q$ at $q_0$ and at each counter label, and entry $0$ at every other state. If $B$ is a non-negative real matrix with rows and columns indexed by $S$ and every column of $B$ indexed by a state in $Q$ is zero, then $BP_{\mathrm{st}}$ is the zero matrix.

## Depends on

- [Reset matrices for the non-negative counter simulation](nonnegative-simulation-resets.md)

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", STACS 2016, LIPIcs 47, Article 11 (2016), doi:10.4230/LIPIcs.STACS.2016.11, arXiv:1506.04885v3, Appendix A, proof of Lemma 4, p. 18, Adam's state reset and its zero-product case.
