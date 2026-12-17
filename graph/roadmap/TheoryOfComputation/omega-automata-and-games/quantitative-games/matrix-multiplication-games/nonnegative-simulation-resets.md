# Reset matrices for the non-negative counter simulation

Let $Q$ be a finite nonempty state set with initial state $q_0\in Q$. Index row vectors by the disjoint union of $Q$ and the four distinct counter labels $x^+,x^-,y^+,y^-$. Let $b$ be the row with entry $1$ at $q_0$ and at each counter label, and entry $0$ elsewhere. The three reset matrices, with rows and columns indexed by the same set, are defined by right multiplication: $vP_x=v_{x^+}b$, $vP_y=v_{y^+}b$, and $vP_{\mathrm{st}}=(\sum_{q\in Q}v_q)b$ for every real row vector $v$. Each matrix has non-negative integer entries.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", STACS 2016, LIPIcs 47, Article 11 (2016), doi:10.4230/LIPIcs.STACS.2016.11, arXiv:1506.04885v3, Appendix A, proof of Lemma 4, p. 18, Adam's matrices.
